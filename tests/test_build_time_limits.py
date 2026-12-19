"""Exercise build diagnostics, cached timing validation and process boundaries."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import build_time_limits as limits


class BuildLimitsTest(unittest.TestCase):
    def test_changed_files_and_root(self):
        log = """
        ✔ [2/5] Built EconCSLib (901ms)
        ✔ [3/5] Built EconCSLib.A (600s)
        ⚠ [4/5] Built EconCSLib.B (600.1s)
        ✔ [5/5] Built EconCSLib.B (3s)
        ✔ [1/5] Built Mathlib.A (750s)
        """
        times = limits.module_times(log)
        self.assertEqual(times, {"EconCSLib": 0.901, "EconCSLib.A": 600, "EconCSLib.B": 600.1})
        self.assertEqual(limits.module_of("EconCSLib.lean"), "EconCSLib")
        self.assertIsNone(limits.module_of("tests/Client.lean"))
        changed = {limits.module_of(f): f for f in ["EconCSLib/A.lean", "EconCSLib/B.lean"]}
        self.assertEqual(limits.violations(times, changed, limits.FILE_LIMIT_SECONDS),
                         [limits.Violation("EconCSLib/B.lean", 600.1)])

    def test_time_bound_to_outputs_and_memory_cap(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            path = "EconCSLib/A.lean"
            output = root / ".lake/build/lib/lean/EconCSLib/A.olean"
            output.parent.mkdir(parents=True)
            output.write_bytes(b"public")
            limits.record_seconds(root, path, 12.5)
            self.assertEqual(limits.recorded_seconds(root, path), 12.5)
            self.assertIsNone(limits.recorded_seconds(root, path, added=True))
            limits.record_seconds(root, path, 13.5, added=True)
            self.assertEqual(limits.recorded_seconds(root, path, added=True), 13.5)
            output.with_suffix(".olean.private").write_bytes(b"new private data")
            self.assertIsNone(limits.recorded_seconds(root, path))

    @patch.object(limits, "added_files", return_value=frozenset())
    @patch.object(limits, "changed_modules", return_value={"EconCSLib": "EconCSLib.lean"})
    def test_missing_timing_fails_and_prepare_only_removes_untimed_artifacts(self, changed, added):
        with TemporaryDirectory() as directory, redirect_stdout(StringIO()):
            root = Path(directory)
            output = root / ".lake/build/lib/lean/EconCSLib.olean"
            output.parent.mkdir(parents=True)
            output.touch()
            other = output.with_name("Other.olean")
            other.touch()
            log = root / "build.log"
            log.write_text("Replayed EconCSLib")
            self.assertEqual(limits.check(log, "base", root, 600), 1)
            limits.prepare("base", root)
            self.assertFalse(output.exists())
            self.assertTrue(other.exists())
            output.touch()
            log.write_text("Built EconCSLib (3s)")
            self.assertEqual(limits.check(log, "base", root, 600), 0)
            limits.prepare("base", root)
            self.assertTrue(output.exists())
            log.write_text("Replayed EconCSLib")
            self.assertEqual(limits.check(log, "base", root, 600), 0)

    def test_limits_only_apply_to_owned_compilers(self):
        rows = [
            limits.Process(1, 0, 1, 3601, "lake build"),
            limits.Process(2, 1, 2, 3601, "/bin/lean A.lean"),
            limits.Process(3, 2, 3, 3600, "lean B.lean"),
            limits.Process(4, 0, 4, 3601, "lean C.lean"),
        ]
        self.assertEqual(limits.overdue_lean_processes(rows, 1, 3600), [rows[1]])

    def test_memory_counts_anonymous_pages_and_swap(self):
        status = "RssAnon: 12 kB\nRssFile: 200 kB\nVmSwap: 3 kB\n"
        with patch.object(Path, "read_text", return_value=status):
            self.assertEqual(limits.process_memory(1), 15 * 1024)

    @patch.object(limits, "free_memory", return_value=limits.MEMORY_FLOOR_BYTES)
    def test_memory_cap_and_machine_floor(self, free_memory):
        new = limits.OwnedProcess(101, 1, 1)
        old = limits.OwnedProcess(102, 2, 2)
        watch = limits.MemoryWatch(limits.MemoryLimits(added=frozenset({"A.lean"})))
        cap = limits.ADDED_FILE_MEMORY_LIMIT_BYTES
        samples = [(cap, "A.lean"), (cap + 2, "B.lean"),
                   (cap + 1, "A.lean"), (cap + 2, "B.lean")]
        with patch.object(watch, "_sample", side_effect=samples), redirect_stdout(StringIO()), \
                patch.object(watch, "_kill", return_value=True) as stop:
            watch.check({101: new, 102: old})
            stop.assert_not_called()
            watch.check({101: new, 102: old})
            stop.assert_called_once_with(new)
            self.assertEqual(watch.outcome(0), limits.MEMORY_STATUS)
        watch = limits.MemoryWatch(limits.MemoryLimits())
        free_memory.return_value -= 1
        with patch.object(watch, "_sample", side_effect=samples), redirect_stdout(StringIO()), \
                patch.object(watch, "_kill", return_value=True) as stop:
            watch.check({101: new, 102: old})
            stop.assert_called_once_with(old)
            self.assertIsNone(watch.outcome(0))
            self.assertEqual(watch.outcome(1), limits.MEMORY_STATUS)

    @unittest.skipUnless(sys.platform == "linux", "requires Linux pidfds")
    def test_linux_watch_propagates_exit_status(self):
        with redirect_stdout(StringIO()):
            self.assertEqual(limits.watch([sys.executable, "-c", "exit(7)"], 60), 7)


if __name__ == "__main__":
    unittest.main()
