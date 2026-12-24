# Choosing an extensive-game interface

Start with the claim a client needs to check. A move at a particular node, a
probability law on plays and an equilibrium against all deviations need
different data. EconCSLib provides Lean representations and proofs for these
tasks. There is no domain-specific language (DSL) parser here. A front end
can target these representations and compare its output with a hand-written
specification.

## §1. A first tree

Player A can continue or take 3. After continuation, B chooses between
payoffs (5, 4) and (1, 4), written in A, B order. B is indifferent.
The solver chooses the **last** maximizing child, so A anticipates 1 and takes
3. Swapping B's two actions changes A's decision. Preserve the source order
if the generated game must reproduce this solver's choice.

```lean
import EconCSLib.GameTheory.ExtensiveGame.PositionalSolver
import Mathlib.Algebra.Order.Ring.Rat

open GameTree

namespace FirstTree

def leaf (a b : ℚ) : GameTree Bool ℚ :=
  .Leaf fun player => if player then b else a

def reply : GameTree Bool ℚ := .Node true (leaf 5 4) [leaf 1 4]
def game : GameTree Bool ℚ := .Node false reply [leaf 3 0]

example : optPositionalStrategy [0] true (leaf 5 4) [leaf 1 4] = 1 := by
  decide +kernel

example : optPositionalStrategy [] false reply [leaf 3 0] = 1 := by
  decide +kernel

example : IsStandardSubgamePerfect optPositionalStrategy game :=
  optPositionalStrategy_isStandardSubgamePerfect game

end FirstTree
```

The root path is `[]`. The head child has index 0, so `[0]` reaches B even
though play stops at A's outside option. The last proof covers off-path
choices too. It establishes a pure subgame-perfect equilibrium (SPE) of
this finite perfect-information tree without chance. It gives no uniqueness
guarantee.

### Which identity should an action have?

* **Child value.** A structural `GameTree.Strategy` sees the mover and
  child trees. Equal node values receive the same child choice.
* **Child index.** A `GameTree.PositionalStrategy` also sees the path.
  Sibling actions with equal children still have different indices.
  [PositionalSolver](../../EconCSLib/GameTheory/ExtensiveGame/PositionalSolver.lean)
  computes the greatest maximizing index with decidable utility comparison.
* **Observed history.** [The occurrence compiler](../../EconCSLib/GameTheory/ExtensiveGame/Compiler/GameTreeOccurrenceObserved.lean)
  distinguishes complete typed histories. Its `GameTree.toOccurrenceObservedGame`
  shares the [endpoint compiler's](../../EconCSLib/GameTheory/ExtensiveGame/Compiler/GameTreeObserved.lean)
  actions, which are child values with membership proofs. Duplicating the
  same child in one list does not create two such actions. Retain an index
  or encode a distinct label when those moves must remain observable.

For structural `σ` and positional `τ`, `σ.RealizedBy τ` says the index chosen
by `τ` carries the child chosen by `σ` at every position and node. Under that
hypothesis, [`Strategy.RealizedBy.isSubgamePerfectOn_iff`](../../EconCSLib/GameTheory/ExtensiveGame/GameTreePositional.lean)
identifies `IsSubgamePerfectOn σ g` with `IsStandardSubgamePerfect τ g` for
a fixed tree `g`. Positional deviations can still depend on the whole path.
The solver supplies this witness for `optStrategy`. A positional strategy
choosing different child values at equal nodes need not have a structural
representative. The occurrence compiler proves its own standard SPE result
for `occurrenceBackwardInductionProfile` on its complete subgame system.

## §2. Choose an import

Use `import EconCSLib` for the stable aggregate. For a smaller dependency
surface or a specialized extension, append one suffix below to
`EconCSLib.GameTheory.ExtensiveGame.Interface.`. For example, finite
execution uses `import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite`.
The links show the actual imports.

| Need | Suffix | What to supply or check |
|---|---|---|
| States, legal moves and observations | [StructuralCore](../../EconCSLib/GameTheory/ExtensiveGame/Interface/StructuralCore.lean) | An `Arena` with state-dependent actions. Add control and information without choosing a payoff. |
| Controlled histories and recall | [Core](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Core.lean) | Add bounded execution and prove the relevant finiteness, recall or subgame assumptions. |
| A history-dependent objective | [Objective](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Objective.lean) | Keep the accumulated history when equal endpoints earn different payoffs. |
| Pure winning or determinacy | [Winning](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Winning.lean) | Specify the winning condition. Determinacy uses additional hypotheses such as perfect information and no chance. |
| Almost-sure winning | [Winning.Stochastic](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Winning/Stochastic.lean) | Supply a probability law for probability-one claims. |
| Exact bounded queries | [Execution.Finite](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Execution/Finite.lean) | Give executable policies, terminal decisions and a horizon. |
| Infinite discrete-time plays | [Execution.Infinite](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Execution/Infinite.lean) | Supply a path measure and its compatibility with finite execution. |
| Measurable kernels | [Execution.Analytic](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Execution/Analytic.lean) | Provide measurable structures and legal policy kernels, including for non-atomic laws. |
| Discrete model comparison | [Relations.Discrete](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Relations/Discrete.lean) | Choose isomorphism, information refinement, simulation or coupling. |
| Compiler contracts | [Preservation](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Preservation.lean) | State the relation strength and direction. This entry also includes measure-valued path laws. |
| Pure, behavioral or mixed equilibrium | [Equilibrium.Discrete](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Equilibrium/Discrete.lean) | Fix the root, admissible strategies and payoff semantics. |
| Tree, imperfect-information or simultaneous-move compilation | [Compilation.Discrete](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Compilation/Discrete.lean) | Check the source-specific strategy translation and horizon convention. |
| Path utility and continuation equilibrium | [Equilibrium.Analytic](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Equilibrium/Analytic.lean) | State the utility and the retained prefix. Supply the representation or integrability evidence the theorem needs. |
| Resetting the clock | [Restart](../../EconCSLib/GameTheory/ExtensiveGame/Interface/Restart.lean) | `Equilibrium.Analytic` already exports the fresh-clock laws and equilibrium predicates. Add `Restart` for compatibility, factorization and equilibrium transfer. |

## §3. Check a translation

### Information and chance

1. List the moves at each decision. Terminality means the action type is
   empty. A stale mover label at a terminal state creates no decision. A
   live state with no player mover still needs a law to model chance.
2. Specify what a player can see and how a shared abstract action becomes a
   legal concrete move. Check which information values are represented.
   An unused strategy coordinate can break injectivity of a translation.
   In a simultaneous-move game, verify that equal permitted observations
   and personal memory yield equal information. When information recurs at
   different times, time-indexed kernels can disclose a hidden clock. Require
   a common player action law across occurrences for a clock-free model.
3. In `KernelArena.EffectiveKernelBehavioralProfile`, supply an abstract law
   at every information value of a live prefix, reachable or not. The policy
   is never queried at a terminal prefix, so the same information value may
   occur at both and no terminal bit is needed. An analytic representation
   does require information that separates them, because its kernel is zero at
   terminal prefixes
   (`RealizedActionPolicy.isEmpty_action_iff_of_informationAt_eq`).
4. Compare the realized chance law with the prescribed law using
   `FiniteLaw.Equivalent`. Two half-weight atoms can realize one action
   of mass one. A comparison of atom lists would reject that implementation.

### Time, payoffs and error

A finite state space can have arbitrarily long histories. At horizon `H`,
`Arena.StochasticHistoryPolicy.stoppedExpectedPayoffFrom` counts unfinished
histories as zero. If every terminal payoff has absolute value at most `M`,
[`truncationEstimate_error`](../../EconCSLib/GameTheory/ExtensiveGame/Execution/TruncationBound.lean)
bounds the difference from **any later finite horizon** by `M` times the
unfinished mass at `H`. This uses the same payoff on retained histories.
For a payoff indexed by prefix length, also check that appending absorbing
events leaves a terminal payoff unchanged.

An eventual-payoff claim needs a separate argument about the path law.
Almost-sure termination alone gives neither a uniform horizon nor a finite
expected duration. A finite query on an effective law does not supply an
algorithm for integrating arbitrary measurable functions. For conditioning,
`FiniteLaw.conditionOnFiber` returns `none` at zero mass. Specify off-path
continuation behavior separately.

### Strategies, deviations and roots

* The [finite pure Nash checker](../../EconCSLib/GameTheory/ExtensiveGame/Observed/FinitePureNash.lean)
  enumerates pure deviations for one history and horizon. `check` takes a
  candidate, `all` returns a finite set and `find` also needs a profile
  enumeration order. The conclusion concerns the bounded payoff.
* To carry Nash from the source to the target, account for **every target
  unilateral deviation**. One sufficient route matches its outcome with a
  source deviation and proves payoff compatibility. The
  [extra-button example](../../EconCSLib/Examples/GameForm.lean) covers
  a new action without a surjective strategy map. Agreement along the
  original play or a coupling of the original outcomes leaves this proof open.
* A declared continuation list can omit a profitable deviation in another
  subgame. In [observed pure SPE](../../EconCSLib/GameTheory/ExtensiveGame/Observed/SPE.lean),
  `IsPureNashOnRoots` uses designated roots, `IsPureSubgamePerfectOn` uses
  a lawful system and `IsPureStandardSubgamePerfect` requires a
  `CompleteSubgameSystem`. Total terminal payoffs also need termination
  evidence. Check the root scope of any mixed-to-behavioral realization.
* For a bounded path utility, `IsTailNashOnPresentation` evaluates the
  suffix as a new path. `IsSubgamePerfectOn` restores the original prefix
  with `originalObjectiveAt`. They agree on the same roots when prefix
  restoration preserves the objective, as shown by
  `isSubgamePerfectOn_iff_isTailNashOnContinuations`. For unbounded path
  utilities, `IsNashAmongIntegrableDeviations` compares each player against
  deviations for which that player's own payoff is integrable.
* An **absolute continuation** retains the prefix and absolute time. A
  **fresh restart** begins at time zero with an initial event marker.
  Policies can read either difference. The
  [restart transfer](../../EconCSLib/GameTheory/ExtensiveGame/Simulation/Restart/Equilibrium.lean)
  uses `FreshRestartDeviationCompatibleAt` for the profile and every
  admitted unilateral deviation. For SPE check this at each required root.
  A compiler can emit `FreshRestartDeviationCompatibleOn` once for the
  selected roots. Rooted action, step and path certificates are alternative
  ways to prove compatibility. A clock-dependent policy may meet the
  criterion at the initial history and fail it at a later decision.

## §4. Example index

Use `import EconCSLib.Examples.ExtensiveGame.` followed by a linked name,
for example `import EconCSLib.Examples.ExtensiveGame.PositionalSolver`.
Each module appears under its main use. Some worked examples also contain
negative tests. The separate [limit example](../../EconCSLib/Examples/GameForm/LimitBoundary.lean)
shows why finite-horizon optimality needs convergence hypotheses for a
claim about infinite play.

### Worked examples and tutorials

| Modules | What to look for |
|---|---|
| [FirstTree](../../EconCSLib/Examples/ExtensiveGame/FirstTree.lean) | Compile the opening example and check both choices and the off-path equilibrium proof. |
| [StochasticCompiler](../../EconCSLib/Examples/ExtensiveGame/StochasticCompiler.lean) | Compare transition fuel with the extra unit needed to read a leaf payoff. |
| [PositionalSolver](../../EconCSLib/Examples/ExtensiveGame/PositionalSolver.lean) | Read off child indices, check repeated siblings and prove standard SPE. |
| [HiddenChoice](../../EconCSLib/Examples/ExtensiveGame/HiddenChoice.lean) | Give two indistinguishable decision states a common action type. |
| [FiniteImperfectCompilation](../../EconCSLib/Examples/ExtensiveGame/FiniteImperfectCompilation.lean) | Compile a compact game and verify recall. |
| [StochasticTreeCompilation](../../EconCSLib/Examples/ExtensiveGame/StochasticTreeCompilation.lean) | Trace a root chance law through bounded execution and compare payoff laws. |
| [SimultaneousBits](../../EconCSLib/Examples/ExtensiveGame/SimultaneousBits.lean) | Serialize hidden simultaneous moves and see how an unused information tag breaks strategy correspondence. |
| [FinitePureNash](../../EconCSLib/Examples/ExtensiveGame/FinitePureNash.lean) | Enumerate unilateral deviations at one history and horizon. |
| [WinningChoice](../../EconCSLib/Examples/ExtensiveGame/WinningChoice.lean) | Compute the winner of a two-action game and check finite determinacy. |
| [RandomTermination](../../EconCSLib/Examples/ExtensiveGame/RandomTermination.lean) | Compare policies with immediate and delayed rewards. |
| [DiscountedReward](../../EconCSLib/Examples/ExtensiveGame/DiscountedReward.lean) | Bound a discounted center at later horizons when the terminal reward repeats. |
| [FiniteHorizonError](../../EconCSLib/Examples/ExtensiveGame/FiniteHorizonError.lean) | Check a signed-payoff search whose radius is attained at the next step. |
| [TerminalAgreement](../../EconCSLib/Examples/ExtensiveGame/TerminalAgreement.lean) | Compare finite cutoffs under a certificate that absorbing steps preserve the terminal payoff. |
| [PrunedConditionalContinuation](../../EconCSLib/Examples/ExtensiveGame/PrunedConditionalContinuation.lean) | Drop zero-weight atoms before running continuation policies, including a 30-step policy run. |
| [FiniteConditionalContinuation](../../EconCSLib/Examples/ExtensiveGame/FiniteConditionalContinuation.lean) | Condition on a possible observation and continue from the retained history. |
| [FiniteCompletePath](../../EconCSLib/Examples/ExtensiveGame/FiniteCompletePath.lean) | Replay bounded terminal histories and hold their final value. |
| [FiniteTruncation](../../EconCSLib/Examples/ExtensiveGame/FiniteTruncation.lean) | Relate an exact radius and positive-tolerance search to an eventual payoff. |

### Counterexamples and limits of a claim

| Modules | What to look for |
|---|---|
| [HistoryDiamond](../../EconCSLib/Examples/ExtensiveGame/HistoryDiamond.lean), [HistoryObjectiveContinuation](../../EconCSLib/Examples/ExtensiveGame/HistoryObjectiveContinuation.lean) | Merged endpoints can have different histories and payoffs. |
| [OccurrenceNonIso](../../EconCSLib/Examples/ExtensiveGame/OccurrenceNonIso.lean) | Forgetting a history can destroy information needed for an isomorphism. |
| [SharedTerminalObservation](../../EconCSLib/Examples/ExtensiveGame/SharedTerminalObservation.lean) | One information value can cover a live and a terminal prefix. A split-atom abstract law realizes a one-atom chance law. |
| [FiniteEFGWellFormedness](../../EconCSLib/Examples/ExtensiveGame/FiniteEFGWellFormedness.lean), [ObservedInfoRealization](../../EconCSLib/Examples/ExtensiveGame/ObservedInfoRealization.lean) | Declared information values can lack a representing decision. |
| [FiniteReachableUnfolding](../../EconCSLib/Examples/ExtensiveGame/FiniteReachableUnfolding.lean), [StructuralTermination](../../EconCSLib/Examples/ExtensiveGame/StructuralTermination.lean) | Separate finite states, finite reachable histories, uniform length and well-foundedness. |
| [ReachableNoChance](../../EconCSLib/Examples/ExtensiveGame/ReachableNoChance.lean) | An unreachable nature state defeats a global no-chance assertion. |
| [RecallHierarchy](../../EconCSLib/Examples/ExtensiveGame/RecallHierarchy.lean), [AbsentMinded](../../EconCSLib/Examples/ExtensiveGame/AbsentMinded.lean) | Separate forms of recall and expose repeated sampling at one decision key. |
| [RootScopedKuhn](../../EconCSLib/Examples/ExtensiveGame/RootScopedKuhn.lean), [InfiniteInformationKuhnBoundary](../../EconCSLib/Examples/ExtensiveGame/InfiniteInformationKuhnBoundary.lean) | Test realization across roots and distinguish declared from represented information. |
| [DesignatedContinuationSPEBoundary](../../EconCSLib/Examples/ExtensiveGame/DesignatedContinuationSPEBoundary.lean) | A designated list can miss a lawful subgame. |
| [TwoStepImperfectNoWinner](../../EconCSLib/Examples/ExtensiveGame/TwoStepImperfectNoWinner.lean), [WinningSemantics](../../EconCSLib/Examples/ExtensiveGame/WinningSemantics.lean) | Hidden moves can preclude a pure winner. Robust pathwise winning can differ from winning against every pure profile. |
| [CouplingBoundary](../../EconCSLib/Examples/ExtensiveGame/CouplingBoundary.lean) | A relational coupling need not come from an equivalence of carriers. |
| [HistoryDependentKernelBoundary](../../EconCSLib/Examples/ExtensiveGame/HistoryDependentKernelBoundary.lean), [EventHistoryKernelBoundary](../../EconCSLib/Examples/ExtensiveGame/EventHistoryKernelBoundary.lean) | A policy may need earlier states or the action that led to the latest state. |
| [ObservedEventKernelBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedEventKernelBoundary.lean) | A blind observation can lose information a full event policy uses. |
| [NonmeasurableFiberLegalityBoundary](../../EconCSLib/Examples/ExtensiveGame/NonmeasurableFiberLegalityBoundary.lean) | Outer measure one can fail to certify legal action selection. |
| [MeasurableKernelContinuationNashBoundary](../../EconCSLib/Examples/ExtensiveGame/MeasurableKernelContinuationNashBoundary.lean) | A root-optimal profile can make a poor off-path choice. |
| [MeasurableKernelFreshRestartClockBoundary](../../EconCSLib/Examples/ExtensiveGame/MeasurableKernelFreshRestartClockBoundary.lean) | A time-dependent policy can change its move after a clock reset. |

### Execution and semantic regression tests

| Modules | What to look for |
|---|---|
| [TerminalMoverIgnored](../../EconCSLib/Examples/ExtensiveGame/TerminalMoverIgnored.lean), [TerminalStoppedExecution](../../EconCSLib/Examples/ExtensiveGame/TerminalStoppedExecution.lean) | Ignore terminal mover labels and stop querying actions after termination. |
| [CompletePlayBoundary](../../EconCSLib/Examples/ExtensiveGame/CompletePlayBoundary.lean) | Compare terminal stuttering with a genuinely infinite play. |
| [FiniteLawIntegral](../../EconCSLib/Examples/ExtensiveGame/FiniteLawIntegral.lean), [FiniteExecutionIntegral](../../EconCSLib/Examples/ExtensiveGame/FiniteExecutionIntegral.lean) | Compare exact expectations with finite Dirac integrals and a history trajectory integral. |
| [FiniteMarkovChain](../../EconCSLib/Examples/ExtensiveGame/FiniteMarkovChain.lean), [FiniteMarkovChainSemantics](../../EconCSLib/Examples/ExtensiveGame/FiniteMarkovChainSemantics.lean) | Compute first-hit rewards and durations, then check their integral meanings. |
| [ReusableSemantics](../../EconCSLib/Examples/ExtensiveGame/ReusableSemantics.lean) | Instantiate general outcome and continuation interfaces. |
| [TerminalKernelBoundary](../../EconCSLib/Examples/ExtensiveGame/TerminalKernelBoundary.lean), [ContinuousKernelBoundary](../../EconCSLib/Examples/ExtensiveGame/ContinuousKernelBoundary.lean) | Check terminal kernels and a continuous transition law. |
| [ObservedChanceKernelBridgeBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedChanceKernelBridgeBoundary.lean), [RealizedInformationBoundary](../../EconCSLib/Examples/ExtensiveGame/RealizedInformationBoundary.lean) | Trace recurring abstract information into dependent concrete action bundles. |
| [ObservedChanceRealizedPresentationBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedChanceRealizedPresentationBoundary.lean) | Package a realized information policy as an analytic presentation. |
| [ObservedChanceCountablePresentationBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedChanceCountablePresentationBoundary.lean), [ObservedChanceCountableSparsePlayersBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedChanceCountableSparsePlayersBoundary.lean) | Encode reachable histories even with uncountably many unused player identifiers. |
| [ObservedChanceMeasurableUncountableBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedChanceMeasurableUncountableBoundary.lean), [ObservedNonAtomicKernelBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedNonAtomicKernelBoundary.lean) | Model a reachable continuum of moves and select a non-atomic law. |
| [ObservedKernelProfileAssemblyBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedKernelProfileAssemblyBoundary.lean) | Assemble the policies of two active players. |
| [ObservedMeasurableKernelOutcomeBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedMeasurableKernelOutcomeBoundary.lean), [ObservedMeasurableKernelAlmostSureOutcomeBoundary](../../EconCSLib/Examples/ExtensiveGame/ObservedMeasurableKernelAlmostSureOutcomeBoundary.lean) | Evaluate one-step rewards and unbounded random stopping. |
| [MeasurableKernelRestartInformationRebaseBoundary](../../EconCSLib/Examples/ExtensiveGame/MeasurableKernelRestartInformationRebaseBoundary.lean) | Rebase time-indexed information for a fresh clock. |
| [RestartEquilibrium](../../EconCSLib/Examples/ExtensiveGame/RestartEquilibrium.lean) | Transfer Nash at the initial history and detect incompatible deviations at a later root. |

### Imports and compatibility tests

| Modules | What to look for |
|---|---|
| [InterfaceImportWitnesses](../../EconCSLib/Examples/ExtensiveGame/InterfaceImportWitnesses.lean) | Verify that excluded names exist when their providers are imported. |
| [RootImportBoundary](../../EconCSLib/Examples/ExtensiveGame/RootImportBoundary.lean), [StructuralCoreImportBoundary](../../EconCSLib/Examples/ExtensiveGame/StructuralCoreImportBoundary.lean), [CoreImportBoundary](../../EconCSLib/Examples/ExtensiveGame/CoreImportBoundary.lean) | Compare the aggregate, the structural core and the broader controlled core. |
| [LegacyApiMigration](../../EconCSLib/Examples/ExtensiveGame/LegacyApiMigration.lean), [SubgameImportBoundary](../../EconCSLib/Examples/ExtensiveGame/SubgameImportBoundary.lean) | Exercise the state-payoff adapters and deterministic subgames. |
| [ControlledApiImportBoundary](../../EconCSLib/Examples/ExtensiveGame/ControlledApiImportBoundary.lean), [ControlledMorphismCoreImportBoundary](../../EconCSLib/Examples/ExtensiveGame/ControlledMorphismCoreImportBoundary.lean), [RecallImportBoundary](../../EconCSLib/Examples/ExtensiveGame/RecallImportBoundary.lean) | Check controlled games, structural maps and recall separately. |
| [ControlledInfrastructureImportBoundary](../../EconCSLib/Examples/ExtensiveGame/ControlledInfrastructureImportBoundary.lean), [ControlledMorphismImportBoundary](../../EconCSLib/Examples/ExtensiveGame/ControlledMorphismImportBoundary.lean) | Test each controlled facade without importing its implementation separately. |
| [ObjectiveImportBoundary](../../EconCSLib/Examples/ExtensiveGame/ObjectiveImportBoundary.lean), [WinningImportBoundary](../../EconCSLib/Examples/ExtensiveGame/WinningImportBoundary.lean), [StochasticWinningImportBoundary](../../EconCSLib/Examples/ExtensiveGame/StochasticWinningImportBoundary.lean) | Distinguish objectives, logical winning and probability-one winning. |
| [FiniteExecutionImportBoundary](../../EconCSLib/Examples/ExtensiveGame/FiniteExecutionImportBoundary.lean), [InfiniteExecutionImportBoundary](../../EconCSLib/Examples/ExtensiveGame/InfiniteExecutionImportBoundary.lean), [AnalyticImportBoundary](../../EconCSLib/Examples/ExtensiveGame/AnalyticImportBoundary.lean) | Check when path measures and measurable kernels become available. |
| [DiscreteRelationsImportBoundary](../../EconCSLib/Examples/ExtensiveGame/DiscreteRelationsImportBoundary.lean), [PreservationImportBoundary](../../EconCSLib/Examples/ExtensiveGame/PreservationImportBoundary.lean) | Keep discrete relations separate from the broader preservation contracts. |
| [DiscreteEquilibriumImportBoundary](../../EconCSLib/Examples/ExtensiveGame/DiscreteEquilibriumImportBoundary.lean), [AnalyticEquilibriumImportBoundary](../../EconCSLib/Examples/ExtensiveGame/AnalyticEquilibriumImportBoundary.lean) | Check the dependencies of bounded and analytic equilibrium. |
| [DiscreteCompilationImportBoundary](../../EconCSLib/Examples/ExtensiveGame/DiscreteCompilationImportBoundary.lean), [RestartImportBoundary](../../EconCSLib/Examples/ExtensiveGame/RestartImportBoundary.lean) | Keep discrete compilers and fresh restarts independently importable. |
| [EFGInfrastructureApiBoundary](../../EconCSLib/Examples/ExtensiveGame/EFGInfrastructureApiBoundary.lean) | Check root terminology, restart transfer and path-law compatibility. |
