# EconCSLib Design Guide

This document describes the current public architecture of EconCSLib. The
source tree under `EconCSLib/` and the stable aggregate import `EconCSLib.lean`
are authoritative.

## Project Scope

EconCSLib provides reusable Lean infrastructure for computational economics,
not a collection of isolated theorem ports. The initial release covers a
deliberately limited set of definitions and proved results while the knowledge
blueprint records broader mathematical targets.

## Architectural Rules

### Keep assumptions local

Structures should store data, not avoidable assumptions. Add requirements such
as `[Fintype]`, `[DecidableEq]`, order, topology, or algebraic structure at the
definition or theorem sites where the mathematics needs them.

When arithmetic needs a field and an order, prefer the weakest suitable
Mathlib assumptions instead of hardcoding `ℝ`. Analytic results may genuinely
need `ℝ`; executable finite developments can often remain polymorphic and
instantiate to `ℚ`.

### Preserve layer boundaries

```text
Foundation/   Math/
      \       /
       domain modules
            |
         Examples/
```

- `Foundation/` contains shared vocabulary and helpers.
- `Math/` contains reusable mathematics and must not depend on EconCS domain
  modules.
- Domain modules may import `Foundation/` and `Math/`.
- `Examples/` contains worked examples and regression targets. It is not part
  of the root import surface.
- `OpenProblem/` contains experimental opt-in interfaces. It is not part of the
  root import surface.

### Prefer existing interfaces

- Search Mathlib before adding custom definitions, structures, or notation.
- Prefer stable predicates and standard types over wrapper abstractions that do
  not remove real complexity.
- Begin Lean files with `module` after the copyright header. Use targeted
  `public import` statements for dependencies that clients need and `import`
  for implementation dependencies. Use `@[expose] public section` for
  definitions that clients need to unfold.
- Run `python3 scripts/check_mathlib_warnings.py` to check all modules,
  including opt-in modules, for warnings, deprecated APIs, legacy imports,
  long proofs, style issues and transitive axiom dependencies. Keep all linters
  active and avoid local option changes.
  See the [style rules and migration table](design/lean-style-migration.md).
- Add intended stable modules to `EconCSLib.lean`.

### Keep the stable Lean tree placeholder-free

Public Lean source under `EconCSLib/` must not contain ordinary `sorry` or
`admit`.
Mathematical targets that are not yet implemented belong in the knowledge
blueprint or issue tracker, not as deferred Lean declarations.

Named theorems/lemmas under `EconCSLib/OpenProblem/` may contain typed
`answer(sorry)` in their result types, with the entire proof `:= by sorry`
only for that same declaration. Each problem fixes its answer type.
See [open-problem verification](design/open-problem-verification.md) for the
placeholder policy, dedicated build, and merge order. Supporting results and
implementations must not depend on unresolved answers.

### Keep noncomputable definitions reviewed

Within game theory and the mathematics it uses, a noncomputable declaration is
an exception that needs a reason. Executable modules stay computable. Analytic
objects such as measures, real-valued integrands and classically chosen
witnesses are marked one declaration at a time, rather than with a
`noncomputable section`. They are built from computable data and tied back to
it by bridge lemmas. Each is listed in
[`scripts/noncomputable_allowlist.json`](../scripts/noncomputable_allowlist.json)
with its `declaration`, `reason` and `bridge_lemmas`.
`scripts/check_noncomputable.py` checks the list against the elaborated Lean
environment. Exceptions for declarations that predate the policy are marked
`baseline`; that set may only shrink. See the computability policy in
[`AGENTS.md`](../AGENTS.md) for the scope and the exact rules.

### Extensive-game compatibility

Run `python3 scripts/check_efg_api.py` to audit the `GameTheory/ExtensiveGame`,
`GameTheory/GameForm`, `Math/Probability` and `Math/DependentFiber` modules.
Example coverage follows the `Examples/ExtensiveGame`, `Examples/GameForm`,
`Examples/FiniteLaw` and `Examples/FiniteMarkovChain` paths, including their
namesake files. Standalone game examples such as `Examples/TicTacToe.lean`
are outside this audit.
The [contract file](../scripts/efg_api.json) records selected public names
independently of the lifecycle of their implementation modules. Each entry
pins the owner, declaration kind, universes, elaborated type, binder names,
explicit, implicit and instance arguments, and selected attributes such as
simplification, reducibility and instance priority. In types, `#0` denotes the innermost bound variable.
This is a signature check. Keep client tests for public imports, definitional
equalities and observable behavior. The [Lean audit](../scripts/EfgAudit.lean)
also checks aggregate reachability and axiom dependencies, inspects
module-local constants and replays safe declarations in the kernel.
The separate finite-chain check
rejects every collision in its own replay base. The combined check permits
only identical, safe declarations already present through external imports.
The [computability policy](../scripts/noncomputable_allowlist.json) applies
separately.

To protect an additional declaration, add its full name with an empty object to
the contract file. Run `python3 scripts/check_efg_api.py --refresh` and review
the diff. Explain any intentional changes to existing contracts in the PR.
The regression tests run with `python3 -m unittest tests/test_check_efg_api.py`.

## Source Layout

| Area | Purpose |
|------|---------|
| `Foundation/` | players, preferences, profile compatibility, argmax, ordered-group helpers, utility theory, lotteries, vNM axioms, and `CostM` |
| `Math/` | fixed-point theorems, simplex helpers, linear algebra, linear programming, and minimax |
| `GameTheory/StrategicGame/` | strategic games, equilibrium, dominance, checkers, mixed strategies, ESS, IESDS, correlated-equilibrium foundations, potential games, and zero-sum games |
| `GameTheory/ExtensiveGame/` | Arena-based games, strategies, plays, subgames, finite trees, backward induction, SPE, normal-form reduction, imperfect information, and stochastic trees |
| `GameTheory/CoalitionalGame/` | transferable-utility games, the core, and Shapley-value infrastructure |
| `SocialChoice/` | social-choice vocabulary, voting theory, and fair division |
| `MarketDesign/Matching/` | matching markets and Gale-Shapley developments |
| `MechanismDesign/Auction/` | mechanism-design and auction infrastructure |
| `Examples/` | opt-in examples and executable regression targets |
| `OpenProblem/` | opt-in experimental open-problem interfaces |

## Design Choices

### Profiles are game-bound

For strategic games, a profile belongs to a specific game: `G.Profile`.
Foundation-level profile vocabulary exists only where it provides reusable
compatibility helpers.

### Extensive games use arenas

The extensive-form layer uses an arena and state-space model so infinite-state
and infinite-horizon games remain representable. Separate finite-tree modules
support backward induction and executable examples.

### Mixed strategies use finite probability coordinates

A mixed strategy is an element of `simplexWeights U (G.strategy i)`. Its
coordinates form a nonnegative function of total weight one. The equivalence
`simplexWeights.equiv` in [Weights.lean](../EconCSLib/Math/Simplex/Weights.lean)
converts to Mathlib's `Convexity.StdSimplex`. The inverse is
`simplexWeights.ofStdSimplex`. Weighted sums and the existing
`stdSimplex.pure` and `stdSimplex.mix` constructors live in
[Simplex.lean](../EconCSLib/Math/Simplex.lean).

### Fair division lives under social choice

Fair division lives under `SocialChoice/FairDivision/`. Indivisible and
divisible resource models share generic vocabulary while keeping specialized
theorem tracks.

## Documentation

- [`design/`](design) contains focused API design notes.
- [`research/`](research) contains selected durable rationale and proof routes.
- [`maintainers/`](maintainers) documents publishing workflows.
- [`knowledge/`](knowledge) is the editable source for the generated knowledge
  blueprint.

Completed execution plans and private work logs do not belong in the public
repository. Use GitHub Issues for actionable tasks and blueprint nodes for
broader mathematical gaps.

## Source References

Recurring sources are registered in
[`knowledge/mdblueprint.yml`](knowledge/mdblueprint.yml) with publisher links.
Do not commit textbook PDFs, scans, or OCR-derived material.
