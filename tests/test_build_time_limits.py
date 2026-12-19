"""Exercise build diagnostics, cached timing validation and process boundaries."""

from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import signal
import subprocess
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

    @patch.object(subprocess, "check_output", return_value="EconCSLib.lean\nEconCSLib/A.lean\n")
    def test_missing_push_base_times_and_caps_every_module(self, git):
        root = Path(".")
        paths = {"EconCSLib": "EconCSLib.lean", "EconCSLib.A": "EconCSLib/A.lean"}
        self.assertEqual(limits.changed_modules(":all", root), paths)
        self.assertEqual(limits.added_files(":all", root), frozenset(paths.values()))
        for call in git.call_args_list:
            self.assertIn("ls-tree", call.args[0])
            self.assertIn("HEAD", call.args[0])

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
            (root / "EconCSLib.lean").touch()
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

    @patch.object(limits, "added_files", return_value=frozenset())
    @patch.object(limits, "changed_modules", return_value={})
    def test_deleted_source_cannot_satisfy_client_import_from_cache(self, changed, added):
        with TemporaryDirectory() as directory, redirect_stdout(StringIO()):
            root = Path(directory)
            path = "EconCSLib/Examples/Removed.lean"
            source = root / path
            source.parent.mkdir(parents=True)
            source.write_text("module\npublic theorem cached : True := True.intro\n")
            client = root / "Client.lean"
            client.write_text("import EconCSLib.Examples.Removed\nexample : True := cached\n")
            library = root / ".lake/build/lib/lean"
            output = (library / path).with_suffix(".olean")
            output.parent.mkdir(parents=True)
            env = dict(os.environ, LEAN_PATH=str(library))
            command = ["lean", f"--root={root}"]
            subprocess.run([*command, "-o", output, source], env=env, check=True, timeout=60)
            self.assertTrue(limits.record_seconds(root, path, 2))
            ir = (root / ".lake/build/ir" / path).with_suffix(".c")
            ir.parent.mkdir(parents=True)
            ir.touch()
            # A cache restored from another branch may have no overlap with
            # this PR's diff. A similarly named live module must survive.
            live = source.with_name("RemovedLater.lean")
            live.touch()
            kept = output.with_name("RemovedLater.olean")
            kept.touch()
            plugin = library / "EconCSLibLinters.olean"
            plugin.touch()
            unrelated = output.parent / "notes.txt"
            unrelated.touch()
            source.unlink()
            subprocess.run([*command, client], env=env, check=True, timeout=60)
            limits.prepare("base", root)
            self.assertTrue(kept.is_file())
            self.assertTrue(plugin.is_file())
            self.assertTrue(unrelated.is_file())
            self.assertFalse(list(output.parent.glob("Removed.*")))
            self.assertFalse(ir.exists())
            result = subprocess.run([*command, client], env=env, timeout=60, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("EconCSLib.Examples.Removed", result.stdout)

    @patch.object(limits, "added_files", return_value=frozenset({"EconCSLib/A.lean"}))
    @patch.object(limits, "changed_modules", return_value={"EconCSLib.A": "EconCSLib/A.lean"})
    def test_fresh_build_line_requires_public_output(self, changed, added):
        with TemporaryDirectory() as directory, redirect_stdout(StringIO()) as report:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("✔ [1/1] Built EconCSLib.A (3s)")
            output = root / ".lake/build/lib/lean/EconCSLib/A.olean"
            output.parent.mkdir(parents=True)
            output.with_suffix(".olean.private").write_bytes(b"orphaned")
            self.assertEqual(limits.check(log, "base", root, 600), 1)
            self.assertIn("0 compiled in this job", report.getvalue())
            self.assertIn("No successful build timing", report.getvalue())
            self.assertFalse(output.with_suffix(limits.RECEIPT_SUFFIX).exists())
            output.write_bytes(b"compiled")
            self.assertEqual(limits.check(log, "base", root, 600), 0)
            self.assertEqual(limits.recorded_seconds(root, "EconCSLib/A.lean", added=True), 3)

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

    def test_cancellation_initiates_cleanup_and_overrides_success(self):
        for number in (signal.SIGINT, signal.SIGTERM):
            previous = signal.getsignal(number)

            def observe():
                signal.raise_signal(number)
                return [limits.Process(123, 1, 123, 0, "build")]

            with (
                self.subTest(number=number), redirect_stdout(StringIO()),
                patch.object(limits.os, "pidfd_open", create=True),
                patch.object(signal, "pidfd_send_signal", create=True),
                patch.object(Path, "is_file", return_value=True),
                patch.object(subprocess, "Popen") as spawn,
                patch.object(limits, "read_process_table", side_effect=observe) as read,
                patch.object(limits, "_observe_owned", return_value=[]),
                patch.object(limits, "_finish_group", return_value=True) as finish,
            ):
                spawn.return_value.pid = 123
                spawn.return_value.wait.return_value = 0
                self.assertEqual(limits.watch(["build"], 60, poll=0.01, grace=0.1), 128 + number)
                read.assert_called_once()
                finish.assert_called_once_with(123, {}, 0.01, 0.1, number)
                spawn.return_value.wait.assert_called_once_with(timeout=1)
                self.assertIs(signal.getsignal(number), previous)

    @unittest.skipUnless(sys.platform == "linux", "requires Linux pidfds")
    def test_linux_cancellation_cleans_up_detached_child(self):
        # Run the monitor in its own process so only it receives cancellation.
        # Both the leader and its detached child have independent fallback deadlines.
        for number, handler in [(signal.SIGTERM, "signal.SIG_IGN"),
                                (signal.SIGINT, "lambda *_: sys.exit(0)")]:
            with self.subTest(number=number), TemporaryDirectory() as directory:
                pid_file = Path(directory) / "detached.pid"
                leader = (
                    "import os, signal, subprocess, sys, time\n"
                    f"signal.signal({int(number)}, {handler})\n"
                    "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(8)'], "
                    "start_new_session=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                    f"with open({str(pid_file)!r}, 'w') as out: out.write(str(p.pid))\n"
                    f"os.kill(os.getppid(), {int(number)})\n"
                    "time.sleep(8)\n"
                )
                monitor = (
                    "import sys; from scripts.build_time_limits import watch; "
                    f"sys.exit(watch([sys.executable, '-c', {leader!r}], 60, poll=.05, grace=.2))"
                )
                run = subprocess.run([sys.executable, "-c", monitor], timeout=6,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                self.assertEqual(run.returncode, 128 + number, run.stdout)
                self.assertIn(limits._process_state(int(pid_file.read_text())), (None, "Z", "X"))

    @unittest.skipUnless(sys.platform == "linux", "requires Linux pidfds")
    def test_linux_watch_propagates_exit_status(self):
        with redirect_stdout(StringIO()):
            self.assertEqual(limits.watch([sys.executable, "-c", "exit(7)"], 60), 7)


if __name__ == "__main__":
    unittest.main()
