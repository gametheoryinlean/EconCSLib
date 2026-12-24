# Lean style and API migration for v4.36

EconCSLib uses the compiler settings in [Lean Pool's Lake file](https://github.com/LeanPool/lean-pool/blob/8f8cc46fdf762fa4321869ca57151730d2d49e58/lakefile.toml)
and follows its [code quality guidance](https://github.com/LeanPool/lean-pool/blob/8f8cc46fdf762fa4321869ca57151730d2d49e58/.github/CODE_QUALITY.md)
for compiler warnings, source options, and the Mathlib and Batteries style checks.
The package keeps its own public imports, open-problem policy, and governance audits.

## Local checks

Run `python3 scripts/check_mathlib_warnings.py` from the repository root with
Python 3.11 or later. This is the same check used by CI.

- All modules use the Lean module system, strict auto-implicit handling, the
  Mathlib standard linter set, and a pending synthesis depth of three.
- The stable library and examples treat Lean warnings as errors. All modules,
  including every opt-in file, are checked for unexpected diagnostics on
  fresh and cached builds. Only the exact open-problem warning about a
  declaration using `sorry` is permitted, at the position of each typed open
  answer. The diagnostic check rejects missing and extra warning locations.
  The placeholder audit checks
  [the allowed source form](open-problem-verification.md) separately.
- Keep options in [lakefile.toml](../../lakefile.toml). The source check
  rejects `set_option`, including local uses, `nolint`, option overrides,
  broad `import Mathlib`, diagnostic commands, and `native_decide`. Use
  targeted imports and kernel-checked proofs such as `decide +kernel`.
- Mathlib's `lint-style` checks text and module names. Batteries' `runLinter`
  checks declarations in a temporary module importing the entire tree.
  Neither check uses any linter exceptions. The temporary module is removed
  after the check and never enters the stable import surface.
- The [compiler plugin](../../scripts/ci/EconCSLibLinters.lean) checks proofs
  in declarations, instances and examples compiled by Lake. The limit is 200
  lines from the first proof token to the last. Comment-only lines are free.
  Blank lines count outside block comments. Each content file may contain up
  to 10,000 nonblank lines of code, excluding comments.
- The [declaration audit](../../scripts/ci/DeclarationAudit.lean) imports the
  compiled modules with private declarations visible. It rejects direct
  imports resolving to `Mathlib` and checks each module's own declarations
  against the merged environment before consulting the axiom cache. It then
  checks direct uses of forbidden option APIs and each safe declaration's
  transitive axioms.
  Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the
  checked open-answer theorems can directly use `sorryAx`. A theorem relying
  on such a result inherits the axiom and fails the audit. The source checker
  rejects `axiom`, `unsafe`, `partial`, `opaque` and `extern` declarations.
  Even the [answer extractor](../../EconCSLib/OpenProblem/Util/Answer.lean)
  uses structural recursion and Lean's standard information-tree visitor.

### Build limits on Linux CI

The [workflow](../../.github/workflows/build.yml) runs the same check under
[the build monitor](../../scripts/build_time_limits.py) before any library
build. Each changed file has a 600-second budget. A Lean process exceeding
3,600 seconds is stopped. New files have a 3 GiB limit for anonymous resident
memory plus swap. The monitor samples once per second and requests a stop
of the largest compiler if available memory plus free swap falls below 1.5 GiB.

The monitor uses Linux process handles and `/proc`. The ordinary local checks
work on macOS too. Before building, CI prunes cached library outputs whose
sources have disappeared. This prevents downstream clients from importing
deleted modules through an old `.olean` file.

CI reuses a timing only when its recorded output digest
matches the compiled artifacts. A new file also needs a record of the memory
cap. CI forces a rebuild when these records are missing or stale.

## Updating downstream code

This migration targets Lean and Mathlib v4.36.0. If a downstream project
needs the previous names, keep its existing EconCSLib revision pinned
until the imports, names and explicit arguments below have been updated
together. The renames are breaking changes. The library does not install a
second set of aliases for the previous spellings.

Several modules, including `StrategicGame.ESS` and `Math.FixedPoint.Brouwer`,
used to import all of Mathlib. Import the Mathlib modules your code needs
directly. In a Lean module, use `public import` for dependencies exposed
through your public declarations.

Change `import EconCSLib.Math.FixedPoint.Brouwer_product` to
`import EconCSLib.Math.FixedPoint.BrouwerProduct`. The root import is unchanged.

Some declarations now take fewer typeclass arguments or accept `Finite`
instead of `Fintype`. Calls using explicit `@` arguments may need adjustment.
Ordinary applications let Lean infer the arguments.

- `GameTree.Kuhn_exists_SPE`, `Kuhn_exists_SPE_on`, `Kuhn_exists_NE`,
  `Kuhn_exists_standardSPE` and `Kuhn_exists_standardNE` now only require a
  total preorder. The first proof chooses a classical comparison. The
  executable backward-induction strategy still takes `[DecidableLE U]`.
- `CoalitionalGame.unanimityGame_induction` requires `[Finite N]` and builds
  a local enumeration for the proof.
- `StrategicGame.mixedNashEquilibrium` takes `[DecidableEq N]` before the game.
  The finite existence theorem does not require decidable equality on the
  strategies. The predicate still tests deviations to **every** mixed strategy.
- `CoalitionalGame.IsEfficient`, `IsAdditive` and `IsImputation` use one
  `[AddCommMonoid U]`. Its zero and addition must agree with the structure
  on the game. Clients that supplied a separate `[AddZeroClass U]` should
  derive it from that monoid. This matters for abstract utility types with
  multiple instances. The usual rational and real instances already agree.
- `MatrixGame.toStrategicGame` only needs the field structure on payoffs.
  The definition of support no longer asks the caller for decidable equality.
- Positional calls to `ExtensiveGame.reachableSubgameAt` take the utility
  type before the player type. The Scarf lemma
  `IndexedLOrder.keylemma_of_dominant` works without a supplied
  `DecidableEq` on the ground set. See the
  [client checks](../../tests/StyleApiClients.lean) for executable examples.

The migration removed redundant or inapplicable `@[simp]` attributes.
The lemmas remain available for explicit rewrites. This affects profile
deviations, online runs, history and path lemmas, matching partners, optimal
auction projections and utilitarian welfare. Voting order constructors use
`@[instance_reducible]` for typeclass search.

Finite enumerations now give their `Fintype` instances explicitly.
Use `Finset.univ` for enumeration. The generated `enumList` and its helper
lemmas are no longer exported. Avoid relying on generated `congr_simp`
and `match_1` names whose presence depends on proof elaboration.

`BehaviorStrategy`, `BehaviorProfile`, `PlayerStrategy`, `subgameAt`,
`MixedProfile` and the indivisible `Allocation` are reducible abbreviations.
`History.toReachable` and `hpkg_aux` are now theorems. The name and
type of `toReachable` are unchanged.

### Reduction across module boundaries

The bodies of `bestGood`, `roundRobinAux` and `envyCycleAllocation` in
`SocialChoice.FairDivision.Indivisible` and the open-problem definition
`CertificationOutput.atoms` are hidden from importing modules. A proof
that previously unfolded them may need an exported equation or a proof of
the relevant property in the defining module.

Other definitions retain definitional reduction by exposing some
implementation details. `StrategicGame.nashMapAux` was a private helper.
`StochasticGameTree.ofGameTree.ofGameTreeList` implements structural recursion
over siblings. WordRAM exposes its initialization and instruction helpers
under `WordRAM.Internal` and `WordRAM.Interaction.Internal`. Prefer
`StrategicGame.nashMap`, `StochasticGameTree.ofGameTree`, `MachineState.initial`
and the respective `step` functions in client code. The
[import tests](../../tests/StyleApiNames.lean) check successful and faulting
instructions by definitional equality.

### Finite probability coordinates

Replace the old function-valued `stdSimplex` with `simplexWeights R I` for
finite `I`. The constructors `stdSimplex.pure` and `stdSimplex.mix` retain their
namespace and produce elements of `simplexWeights`. For a coordinate vector
`p`, function application `p i` and `p.val i` agree by `rfl`. The simplifier
has rules for both spellings of the point mass and mixture coordinates.
Each rule keeps its input spelling. For mixed goals, finish with `rfl` or
use `change` to align the two sides before rewriting.

The executable pushforward
`simplexWeights.map f p` sums fibers using decidable equality on the target.
`simplexWeights.map_val` identifies it with Mathlib's `FunOnFinite.linearMap`.
Use `simplexWeights.equiv` to pass to `Convexity.StdSimplex`. The conversion
recovers a finitely supported representation by classical reasoning.
[These clients](../../tests/SimplexWeights.lean) exercise both directions
and evaluate a rational pushforward in the kernel.

Finite matrix payoffs and pure-response guarantees now compute from the
matrix entries and coordinate sums. The flat index operations `totalCard`,
`prefixSum` and `indexCombine` are executable as well. The inverse
`indexSplit` still selects a witness by classical choice.

## Declaration names

The [name checks](../../tests/StyleApiNames.lean) cover the renamed
definitions, fields and instances, the existing finite-law coupling names
and the seven shortened public auction theorem names. The abbreviations
IC and IR mean incentive compatibility and individual rationality. The shorter
names keep the same auction environment and support conditions.

### [SingleItemAuction](../../EconCSLib/Examples/Online/SingleItemAuction.lean)

| Previous name | Current name |
| --- | --- |
| `Online.Auction.SampleThenThreshold.Favorable.max_pos` | `Online.Auction.SampleThenThreshold.Favorable.maxPosition` |
| `Online.Auction.SampleThenThreshold.Favorable.second_pos` | `Online.Auction.SampleThenThreshold.Favorable.secondPosition` |

### [Subgame](../../EconCSLib/GameTheory/ExtensiveGame/Subgame.lean)

| Previous name | Current name |
| --- | --- |
| `ExtensiveGame.subgameAt_action_fintype` | `ExtensiveGame.subgameAtActionFintype` |
| `ExtensiveGame.subgameAt_isEmpty_decidable` | `ExtensiveGame.subgameAtIsEmptyDecidable` |
| `ExtensiveGame.reachableSubgameAt_action_fintype` | `ExtensiveGame.reachableSubgameAtActionFintype` |
| `ExtensiveGame.reachableSubgameAt_isEmpty_decidable` | `ExtensiveGame.reachableSubgameAtIsEmptyDecidable` |

### [Nash](../../EconCSLib/GameTheory/StrategicGame/Nash.lean)

| Previous name | Current name |
| --- | --- |
| `StrategicGame.evaluate_at_mixed` | `StrategicGame.evaluateAtMixed` |
| `StrategicGame.mixed_g` | `StrategicGame.mixedG` |
| `StrategicGame.g_function` | `StrategicGame.gFunction` |
| `StrategicGame.nash_map` | `StrategicGame.nashMap` |

### [MatrixGame](../../EconCSLib/GameTheory/StrategicGame/ZeroSum/MatrixGame.lean)

| Previous name | Current name |
| --- | --- |
| `MatrixGame.guarantee_I` | `MatrixGame.guaranteeI` |
| `MatrixGame.guarantee_II` | `MatrixGame.guaranteeII` |

`MatrixGame.dualityGap` is defined in
[MatrixGameNash](../../EconCSLib/GameTheory/StrategicGame/ZeroSum/MatrixGameNash.lean).
It can form the raw difference with a linear order on a field.
`MatrixGame.dualityGap_nonneg` additionally assumes `[IsStrictOrderedRing 𝕜]`.

### [Brouwer](../../EconCSLib/Math/FixedPoint/Brouwer.lean)

| Previous name | Current name |
| --- | --- |
| `room_seq` | `roomSeq` |
| `room_point_seq` | `roomPointSeq` |
| `mk_subseq` | `mkSubseq` |

### [BrouwerProduct](../../EconCSLib/Math/FixedPoint/BrouwerProduct.lean)

| Previous name | Current name |
| --- | --- |
| `total_card` | `totalCard` |
| `prefix_sum` | `prefixSum` |
| `index_split` | `indexSplit` |
| `index_combine` | `indexCombine` |
| `z_uniform` | `zUniform` |
| `project_to_product` | `projectToProduct` |
| `embed_from_product` | `embedFromProduct` |

### [Scarf](../../EconCSLib/Math/FixedPoint/Scarf.lean)

| Previous name | Current name |
| --- | --- |
| `IndexedLOrder.M_set` | `IndexedLOrder.candidateSet` |
| `IndexedLOrder.is_maximal_in_M_set` | `IndexedLOrder.IsMaximalCandidate` |
| `IndexedLOrder.m_element` | `IndexedLOrder.mElement` |
| `IndexedLOrder.pick_colorful_point` | `IndexedLOrder.pickColorfulPoint` |

### [Coupling](../../EconCSLib/Math/Probability/FiniteLaw/Coupling.lean)

The earlier finite-law release already uses these spellings.

| Previous name | Current name |
| --- | --- |
| `FiniteLaw.relCoupling_refl` | `FiniteLaw.relCouplingRefl` |
| `FiniteLaw.relCoupling_pure` | `FiniteLaw.relCouplingPure` |

### [BayesianSingleItem](../../EconCSLib/MechanismDesign/Auction/BayesianSingleItem.lean)

| Previous name | Current name |
| --- | --- |
| `BayesianSingleItemAuction.interimEnvelopeFormula_and_paymentFormula_of_isIncentiveCompatible_of_hasInterimEnvelopeDerivative` | `BayesianSingleItemAuction.interimEnvelopeFormula_and_paymentFormula_of_IC_of_hasInterimEnvelopeDerivative` |
| `BayesianSingleItemAuction.interimExpectedPayment_le_alloc_mul_sub_integral_of_isIncentiveCompatible_of_isIndividuallyRationalOnSupport` | `BayesianSingleItemAuction.interimExpectedPayment_le_alloc_mul_sub_integral_of_IC_of_IR_onSupport` |

### [OptimalSingleItem](../../EconCSLib/MechanismDesign/Auction/OptimalSingleItem.lean)

| Previous name | Current name |
| --- | --- |
| `BayesianSingleItemAuction.expectedSellerRevenueInEnvironment_eq_myersonPaymentRevenueInEnvironment_of_isDSIC_of_isZeroNormalized` | `BayesianSingleItemAuction.expectedSellerRevenue_eq_myersonPaymentRevenue_of_isDSIC_of_isZeroNormalized` |
| `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_isExpectedSellerRevenueOptimalInEnvironmentAmongFeasibleICIRIntegrable_of_isRegular` | `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_optimalAmongFeasibleICIRIntegrable_of_isRegular` |
| `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_isExpectedSellerRevenueOptimalInEnvironmentAmongRevenueComparable` | `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_optimalAmongRevenueComparable` |
| `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_isExpectedSellerRevenueOptimalInEnvironmentAmongRevenueUpperBounded` | `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_optimalAmongRevenueUpperBounded` |
| `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_isIncentiveCompatible_and_individuallyRationalOnSupport_of_isRegular` | `BayesianSingleItemAuction.virtualSurplusMaximizingAuction_isIC_and_IR_onSupport_of_isRegular` |

### [Search](../../EconCSLib/OpenProblem/New/Complexity/WordRAM/Search.lean)

| Previous name | Current name |
| --- | --- |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.input_model` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputModel` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.input_program` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputProgram` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.input_coefficient` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputCoefficient` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.input_exponent` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputExponent` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.output_model` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputModel` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.output_program` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputProgram` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.output_coefficient` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputCoefficient` |
| `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.output_exponent` | `EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputExponent` |

### [Existence](../../EconCSLib/SocialChoice/FairDivision/Divisible/Existence.lean)

| Previous name | Current name |
| --- | --- |
| `SocialChoice.FairDivision.Divisible.strom_piece` | `SocialChoice.FairDivision.Divisible.stromPiece` |
| `SocialChoice.FairDivision.Divisible.strom_value` | `SocialChoice.FairDivision.Divisible.stromValue` |

### [Decisive](../../EconCSLib/SocialChoice/Voting/Decisive.lean)

| Previous name | Current name |
| --- | --- |
| `SocialChoice.Voting.exists_nonempty_decisive_of_size` | `SocialChoice.Voting.HasNonemptyDecisiveSetOfSize` |

### [VotingRules](../../EconCSLib/SocialChoice/Voting/VotingRules.lean)

| Previous name | Current name |
| --- | --- |
| `SocialChoice.Voting.margin_pos` | `SocialChoice.Voting.MarginPos` |

WordRAM helpers in `Internal` support definitional reduction of the public
machine steps and may change. Clients should call the public steps.
`ProfileSurgery` keeps the implementation of `zBallot` opaque to imports.
