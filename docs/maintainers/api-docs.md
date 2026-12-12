# API Documentation Pipeline

EconCSLib publishes a generated Lean API reference.

- **Live site:** <https://gametheoryinlean.github.io/econcslib_doc/>
- **Generator:** [`gametheoryinlean/docgen`](https://github.com/gametheoryinlean/docgen)
- **Build project:** [`docbuild/`](../../docbuild)
- **Generated output repository:** `gametheoryinlean/econcslib_doc`

Generated HTML is not committed to EconCSLib.

## Design

The `docgen` fork emits HTML only for EconCSLib modules and rewrites references
to Mathlib or Lean-core declarations to the official
[Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/).
This keeps the generated site small while preserving navigable external links.
Only elaborated constants and explicitly requested documentation references get
external declaration searches; unknown inline code is not assumed to name an
external declaration. The hosted Mathlib docs may be newer than our pinned version.

`docbuild/` is a nested Lake project. Its toolchain must match the main
repository toolchain, and its shared package directory reuses the main
Mathlib cache. For Lean v4.36, both doc-gen4 and its extra dependencies are
pinned to reviewed commits; the shared Cli revision matches Mathlib.

## Local Build

Build the library first:

```bash
lake exe cache get
lake build
```

Then use the convenience wrapper:

```bash
python3 scripts/build_api_docs.py
python3 scripts/build_api_docs.py --serve 8000
```

On a warm checkout, use `python3 scripts/build_api_docs.py --no-update`.
Use the wrapper instead of invoking the raw Lake docs facet: it verifies
the shared dependency revisions and toolchains, and cleans stale HTML, marker files and the SQLite API database
before generating the stable import surface (it does not generate external
dependency or opt-in module pages). The verifier checks the search index and
all rendered local HTML page/anchor links, including inherited projections, and
rejects accidental external redirects for local declarations and modules.

Output is written to `docbuild/.lake/build/doc/`.

## Deployment

`.github/workflows/docs.yml` builds and verifies documentation on pull requests
to `main`, but never deploys from a pull request. Deployment is restricted to
the official `gametheoryinlean/EconCSLib` repository on `main`, including pushes
and manual runs. Forks build and verify documentation without deploying the
official site. The local wrapper can mirror deployment:

```bash
python3 scripts/build_api_docs.py --deploy --no-push
python3 scripts/build_api_docs.py --deploy
```

Deployment credentials and account-specific maintenance procedures are
configured outside this repository.
