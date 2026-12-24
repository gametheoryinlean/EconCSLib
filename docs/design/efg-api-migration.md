# Migrating extensive-game clients

This guide lists the extensive-game interfaces that were retired, renamed or
changed when execution became terminal-aware, and the import that replaces
each one.

A decision leads to a terminal state with an empty action type. A total
chooser on all states would still have to supply an action there. The
[stopped-execution example](../../EconCSLib/Examples/ExtensiveGame/TerminalStoppedExecution.lean)
reaches this state in one step and proves that four extra steps leave the
entire history unchanged.

## Imports

All module suffixes in the table are relative to
`EconCSLib.GameTheory.ExtensiveGame`.

| Client | Import | Contract |
|---|---|---|
| Payoff-free histories | `Interface.StructuralCore` | Dependent legal actions, mover labels, typed histories and observations |
| Bounded execution | `Interface.Execution.Finite` or `EconCSLib` | Stopped deterministic execution and exact finite-law execution |
| Objectives | `Execution.Objective` | Evaluate complete plays separately from the arena |
| Structure-preserving maps | `Relations.Discrete.Morphism` | Step and history maps, isomorphisms and deterministic simulation |
| Stochastic transport | `Relations.Discrete.StochasticNaturality` | A history isomorphism and matching policies transport the bounded law |
| Weak simulation | `Relations.Discrete.KernelWeakSimulation` | Coupled positive-length target fragments |
| Real simplex profiles | `BehaviorStrategy` | Explicit import for the existing state-based behavioral results |

The generated API reference covers only modules reachable from `EconCSLib`.
For modules that need an explicit import, such as `BehaviorStrategy`,
`Execution.Objective` and `Relations.Discrete`, read the source docstrings.

## Running out of fuel

The bounded payoff evaluators use different conventions at a nonterminal
cutoff, so equal fuel bounds do not guarantee equal payoffs.

| Evaluator | Value when fuel runs out before termination |
|---|---|
| `ExtensiveGame.stoppedPayoff` | `none` |
| `StochasticGameTree.expectedPayoffWithFuel`, `expectedPayoffAtFuel` | `0` on each unfinished branch; reading a leaf also takes one unit |
| `ExtensiveGame.expectedPayoffFrom`, `ExtensiveGame.expectedPayoff` (in `BehaviorStrategy`) | The payoff stored at the current state |

The behavioral evaluator also returns the stored payoff, whatever the fuel, at
a nonterminal state with `mover = none`, because such a state carries no chance
law. Use it for games satisfying `NoChance`.

For the full value of a stochastic tree use the fuel-free
`StochasticGameTree.expectedPayoff`. The
[client tests](../../tests/ExtensiveGameClients.lean) contain a tree with
value `1` that evaluates to `0` with two units of fuel and to `1` with three.

## Execution

- Replace the retired `Play` module and `Arena.finalState` with
  `Arena.stoppedHistory`. A policy receives the accumulated history and
  evidence that its endpoint is nonterminal. Project the first component for
  the state. `ExtensiveGame.stoppedPayoff` returns `none` if fuel runs out
  before termination. The old `finalPayoff` evaluated the current state
  even at a nonterminal cutoff.
- The state-based `Strategy` and `StrategyProfile.actionAt` retain the
  nonterminal premise. A mover label at a terminal state creates no
  additional obligation. The historical `BehaviorStrategy` module remains
  available for the positive-reach and payoff-transfer theorems.

### Stationary measurable policies

Import `Simulation.Kernel.StatePath` for the stationary path executor.
Remove the `ActionPolicy.EndpointExecution` and `ActionPolicy.PathExecution`
arguments. Given a policy, a measurable terminal set and an initial state,
`policy.pathMeasure hterminal initialState` constructs the trajectory law.
Use `prefixMeasure` for joint observations and `coordinateMeasure` for one
time. Both unfold to pushforwards of the trajectory law. The theorem
`coordinateMeasure_eq_endpointMeasure` relates that coordinate to the
finite endpoint kernel.

For executable prefixes, import `Simulation.Kernel.DiscreteBridge` and
use `Arena.pathLaw_eq_of_executable_jointPrefixes` with a discrete measurable
space on complete histories. The identity pushforward in its conclusion
transports the canonical history law to that space. If full equality is
already available, unfold `Arena.pathLaw` directly.

## Tree and information interfaces

A `GameTree.Strategy` is structural: it sees a mover and the list of
children, so equal subtrees at distinct positions receive the same choice.
The names `IsSubgamePerfect`, `IsSubgamePerfectOn`, `Kuhn_exists_SPE` and
`Kuhn_exists_SPE_on` are unchanged. `GameTreePositional` adds
position-indexed strategies and proves
`Strategy.RealizedBy.isSubgamePerfectOn_iff`: `IsSubgamePerfectOn σ g` is
standard subgame perfection of `σ` read as a position-independent strategy on
`g`. `Strategy.RealizedBy.isNashEquilibrium_iff` is the same bridge for
`IsNashEquilibrium σ g` and `IsStandardNashEquilibrium`, and
`IsStandardSubgamePerfect.toStandardNashEquilibrium` is SPE implies NE for
position-indexed strategies. `Kuhn_exists_standardSPE` and
`Kuhn_exists_standardNE` state pure SPE and NE existence for position-indexed
strategies.

For `StochasticGameTree`, index children by `Fin (arity + 1)`, give each
chance node a normalized `FiniteLaw` on these indices, and use a path-aware
`Policy`. The tree is `StochasticGameTree N K` with payoffs in `K`, and
`Policy N K` carries the same parameter. The evaluators require
`[DivisionSemiring K] [CharZero K]` for rational chance weights. Use `ℚ` for values the
kernel can evaluate and `ℝ` for analytic work. Clients of the earlier rational tree keep their payoffs
with `K := ℚ`; `fairCoin_expected_player0` is the rational statement and
`fairCoin_expected_player0_real` its real counterpart.
`expectedPayoff` is the untruncated value, computed by the fuel-free
evaluator `expectedPayoffFrom` by structural recursion on the tree.
`expectedPayoffWithFuel` and `expectedPayoffAtFuel` remain as the bridge to
bounded execution: they take an explicit horizon and return zero when fuel
is exhausted, including at a leaf. Every horizon of at least `depth g` gives
`expectedPayoff` (`expectedPayoffWithFuel_eq_expectedPayoffFrom`,
`expectedPayoffAtFuel_eq_expectedPayoff`). `expectedPayoff_ofGameTree` shows
that on an embedded no-chance tree `ofGameTree g` the expected payoff is
`GameTree.positionalOutcome` of the policy read through
`Policy.toPositional`. `Strategy`, `headStrategy` and
`ChanceProbabilitiesSumToOne` are removed: `Policy` and `headPolicy` replace
the first two, and the chance law is normalized by construction.

For `FiniteImperfectGame`, supply `InfoAction` and an `actionEquiv` at
each labeled state. A strategy chooses a single abstract action per
witnessed nonterminal information set. Pass nonterminality to
`PureStrategy.actionAt` and for both nodes to `actionAt_same_info`. `actionAt_same_info` compares actions after
inverse transport through the two state-specific equivalences.
The predicate `SameActionsOnInfo` is always proved by `sameActionsOnInfo`, so
`InfoWellFormed` keeps only the mover and no-chance conditions. The
[hidden-choice example](../../EconCSLib/Examples/ExtensiveGame/HiddenChoice.lean)
checks both on a small game.

Pass a path after the policy in `expectedPayoffWithFuel`. At the root use
`expectedPayoffAtFuel`, which supplies the empty path.
`ExtensiveGame.TreeShapedFrom` now requires uniqueness of action-bearing
histories. Proof irrelevance of reachability alone cannot establish it.

## Scope

Objectives, representation relations and the historical real simplex
profiles stay outside the root import and need the explicit imports
listed above.

## Choosing an import

Clients using `ExtensiveGame.subgameAt` or `ExtensiveGame.Strategy` alongside
`FiniteArenaExtraction` should import
`EconCSLib.GameTheory.ExtensiveGame.Subgame` explicitly. The aggregate
retains the subgame API. See [entry points](efg-entry-points.md) for the
solver, compiler and analytic interfaces.

## Represented decisions

In `ControlledObservedGame`, apply a pure strategy to a `RepresentedInfo`
coordinate carrying a witness of a live decision. The witness uses
`IsDecision` (an available action). A mover label by itself is insufficient.
Keep the raw strategy space only when indexing every declared label, including
unused labels. `AllDecisionInfoRepresented.nonempty_pureProfile` concerns
the raw space. `ControlledObservedGame.nonempty_pureProfile` instead
provides a represented profile without a no-junk hypothesis. Use
`ActionPresentation.firstProfile` to execute the first available choice
given an explicit ordering of abstract actions. A finite list of reachable
actions does not supply the global terminal test required by the general discrete executor.

A compiler should supply `PreservesRootAndTerminality` on its history
map in addition to the law equations. `PreservesRoot` alone admits a map
from an infinite loop to a single terminal state. Terminal mover labels
are ignored in execution. Strict structural isomorphisms compare the
entire stored mover field on histories, including terminal histories.
Use `normalizeTerminalMovers` to clear them before comparison.
With decidable terminality, `normalizePureProfileEquiv` reindexes pure plans
without changing the action chosen at any live decision.

Use `CrossGameBoundedCompleteHistoryDistributionRealization` to transport
distributions. Exact realizations convert via `toDistribution`. For one
same-game cutoff use `SameDistributionAt`. The exact-law interfaces also
constrain the atom list, so splitting or reordering a positive atom can invalidate them.

## Clocks in controlled path semantics

Import `Observed.Controlled.Compat.AnalyticLaw` and choose the clock explicitly.
For the former `kernelBehavioralCompletePathLawSemantics` behavior use
`freshRestartKernelBehavioralCompletePathLawSemantics`. The first decision
uses time zero at every supplied history, even after previous moves.

For continuation payoffs use `absolutePrefixKernelBehavioralCompletePathLawSemantics`
with the actual absolute time and a joint event prefix ending at each current
history. The first decision uses the kernel at that time and prefix. Paths
are reported from offset zero. The two `_coordinate_one` theorems expose the
first transition law for each choice of clock.

To restrict a unilateral deviation to an original behavioral strategy,
use `IsUnilateralDeviation.representsPlayerActions`. Supply the original
representation, agreement of the other players' strategies and a single
replacement strategy matching the deviator's law at every occurrence.
