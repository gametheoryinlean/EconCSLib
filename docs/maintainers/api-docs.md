# API Documentation Pipeline

EconCSLib publishes a generated Lean API reference.

- **Live site:** <https://gametheoryinlean.github.io/econcslib_doc/>
- **Generator:** [`leanprover/doc-gen4`](https://github.com/leanprover/doc-gen4) v4.36.0
  with the reviewed [external-linking patch](../../docbuild/patches/doc-gen4-v4.36.0-external-linking.patch)
- **Build project:** [`docbuild/`](../../docbuild)
- **Generated output repository:** `gametheoryinlean/econcslib_doc`

Generated HTML is not committed to EconCSLib.

## Design

The external-linking port emits HTML only for EconCSLib modules and rewrites references
to Mathlib or Lean-core declarations to the official
[Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/).
This keeps the generated site small while preserving navigable external links.
Only elaborated constants and explicitly requested documentation references get
external declaration searches; unknown inline code is not assumed to name an
external declaration. The hosted Mathlib docs may be newer than our pinned version.

`docbuild/` is a nested Lake project. Its toolchain must match the main
repository toolchain, and its shared package directory reuses the main
Mathlib cache. For Lean v4.36, both doc-gen4 and its extra dependencies are
pinned to reviewed commits; the shared Cli revision matches Mathlib. Until the
organization's docgen fork publishes the v4.36 port, the wrapper verifies the
exact official source revision, applies the checked-in patch to the cached
package, and verifies the resulting full Git tree. It refuses unrelated local
changes; no source is committed into the main library.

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
Always use the wrapper: a raw `lake build EconCSLib:docs` on an unpatched
checkout would generate dependency documentation too.

The wrapper cleans stale HTML, marker files and the SQLite API database
before generating the stable import surface (it does not generate external
dependency or opt-in module pages).

Output is written to `docbuild/.lake/build/doc/`.

## Deployment

`.github/workflows/docs.yml` builds and verifies documentation on pull requests
to `main`, but never deploys from a pull request. Deployment is restricted to
pushes to `main` and manual workflow runs on `main`. The local wrapper can mirror deployment:

```bash
python3 scripts/build_api_docs.py --deploy --no-push
python3 scripts/build_api_docs.py --deploy
```

Deployment credentials and account-specific maintenance procedures are
configured outside this repository.
