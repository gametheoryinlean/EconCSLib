/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Core

/-!
# Core/discrete import boundary

The core facade provides typed deterministic and stochastic history execution
plus payoff-free controlled information. Payoff-aware observed games, infinite
event-time execution, and discrete kernel arenas remain opt-in.
-/

@[expose] public section

example := @ControlledGame
example := @ExtensiveGame.ControlledObservedGame
example := @ExtensiveGame.ControlledObservedGame.completeInformation
example := @ExtensiveGame.ControlledObservedGame.ContinuationRootPresentation.initialOnly
example := @ExtensiveGame.ControlledObservedGame.ContinuationRootPresentation.allHistories
example := @ExtensiveGame.ControlledObservedGame.SubgameSystem.initialOnly
example := @ExtensiveGame.ControlledObservedGame.isLawfulSubgameRoot_relabelPlayers_iff
example := @ExtensiveGame.ControlledObservedGame.SubgameSystem.relabelPlayers
example := @ExtensiveGame.ControlledObservedGame.CompleteSubgameSystem.relabelPlayers
example := @Arena.CompletePlayFromHistory
example := @Arena.HasLengthBoundAt
example := @Arena.IsWellFoundedAt
example := @ExtensiveGame.ControlledObservedGame.AllDecisionInfoRepresented
example := @ExtensiveGame.ControlledObservedGame.FiniteEFGHypotheses
example := @ExtensiveGame.ControlledObservedGame.RecallCertificate
example := @ExtensiveGame.ControlledObservedGame.SignalRecallCertificate
example := @ExtensiveGame.ControlledObservedGame.PublicRecallCertificate
example := @Arena.StochasticHistoryPolicy

namespace CompleteInformationInstanceBoundary

open ExtensiveGame

variable {N : Type*} (base : ControlledGame N) (i : N)

/-- Complete information uses the decision histories of the given base game. -/
abbrev observed :=
  ControlledObservedGame.completeInformation base

/-- Decidable equality on histories is reused without a constructor-specific
typeclass assumption. -/
example [DecidableEq (base.toArena.HistoryFrom base.init)] :
    DecidableEq ((observed base).Observation i) :=
  inferInstance

/-- Finite histories induce finite decision-history information subtypes
without requiring decidable mover equality. -/
example [Finite (base.toArena.HistoryFrom base.init)] :
    Finite ((observed base).InfoState i) :=
  inferInstance

end CompleteInformationInstanceBoundary

namespace TerminalMoverDecisionBoundary

open ExtensiveGame

/-- A terminal one-state game whose irrelevant mover label is deliberately
left unnormalized. -/
def terminalPlayerLabeledBase : ControlledGame Unit where
  State := Unit
  Action := fun _state => Empty
  next := fun _state action => nomatch action
  init := ()
  mover := fun _state => some ()

/-- Every state of the one-state game is terminal. -/
theorem terminalPlayerLabeledBase_isTerminal
    (state : terminalPlayerLabeledBase.State) :
    terminalPlayerLabeledBase.isTerminal state :=
  ⟨fun action => nomatch action⟩

/-- Complete information creates no decision coordinate from a terminal
player label. This is the regression for the nonterminal `infoAt` contract. -/
theorem decisionHistory_isEmpty :
    IsEmpty
      (ControlledObservedGame.CompleteInformation.DecisionHistory
        terminalPlayerLabeledBase ()) :=
  ⟨fun information =>
    (not_nonempty_iff.mpr
      (terminalPlayerLabeledBase_isTerminal information.1.1))
      information.property.2⟩

/-- The resulting strategy is the unique vacuous function on an empty
decision-information carrier. -/
def vacuousPureStrategy :
    (ControlledObservedGame.completeInformation terminalPlayerLabeledBase).PureStrategy
      () :=
  fun information =>
    (decisionHistory_isEmpty.false information.1).elim

end TerminalMoverDecisionBoundary

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `ExtensiveGame.ObservedGame,
      `KernelArena,
      `Arena.pathLaw,
      `ExtensiveGame.ObservedChanceGame.withChanceKernel] do
    if env.contains name then
      throwError "Unexpected import of {name}"
