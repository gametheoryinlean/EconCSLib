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

## Tree and information interfaces

A structural policy sees a mover and the list of children. Equal subtrees
at distinct positions therefore receive the same choice. The following
names state exactly which policy space the result quantifies over.

| Previous name | Current name in `GameTree` |
|---|---|
| `IsSubgamePerfect` | `IsGlobalEndpointSubgamePerfect` |
| `IsSubgamePerfectOn` | `IsGlobalEndpointSubgamePerfectOn` |
| `optStrategy_isSubgamePerfect` | `optStrategy_isGlobalEndpointSubgamePerfect` |
| `Kuhn_exists_SPE` | `Kuhn_exists_globalEndpointSPE` |
| `Kuhn_exists_SPE_on` | `Kuhn_exists_globalEndpointSPE_on` |
| `zermelo_exists_pure_SPE` | `zermelo_exists_pure_globalEndpointSPE_on` |

The corresponding projection lemmas use the new predicate names. The old
names are removed without deprecated aliases, because they claimed standard
subgame perfection. Standard subgame perfection with independent choices at
equal occurrences requires a separate argument. The knowledge nodes record
that proof gap.

For `StochasticGameTree`, index children by `Fin (arity + 1)`, give each
chance node a normalized `FiniteLaw` on these indices, and use a path-aware
`Policy`. Payoffs are real. `expectedPayoffAtFuel` requires an explicit
horizon and returns zero if fuel is exhausted, even at a leaf.
`expectedPayoff` uses the horizon `depth g`, and every larger horizon gives the
same value. `Strategy`, `headStrategy` and `ChanceProbabilitiesSumToOne` are
removed: `Policy` and `headPolicy` replace the first two, and the chance law
is normalized by construction.

For `FiniteImperfectGame`, supply `InfoAction` and an `actionEquiv` at
each labeled state. A strategy chooses a single abstract action per
witnessed information set. `actionAt_same_info` compares actions after
inverse transport through the two state-specific equivalences.
`SameActionsOnInfo` is now the theorem `sameActionsOnInfo`, so
`InfoWellFormed` keeps only the mover and no-chance conditions. The
[hidden-choice example](../../EconCSLib/Examples/ExtensiveGame/HiddenChoice.lean)
checks both on a small game.

## Scope

Objectives, representation relations and the historical real simplex
profiles stay outside the root import and need the explicit imports
listed above.
