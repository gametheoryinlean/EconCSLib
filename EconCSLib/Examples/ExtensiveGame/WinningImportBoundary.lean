/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Winning

/-!
# Logical winning import boundary

The winning facade exposes winning conditions, pure/quasi winning strategies,
determinacy predicates, and explicit finite/well-founded hypothesis packages.
It does not import stochastic path laws or analytic kernels.
-/

@[expose] public section

example := @Arena.WinningConditionFrom.IsTwoPlayerZeroSum
example := @ExtensiveGame.ControlledObservedGame.HasPathwiseWinningStrategy
example := @ExtensiveGame.ControlledObservedGame.IsTwoPlayerDetermined
example := @ExtensiveGame.ControlledObservedGame.FiniteTwoPlayerHypotheses
example := @ExtensiveGame.ControlledObservedGame.FiniteTwoPlayerHypotheses.isTwoPlayerDetermined
example := @ExtensiveGame.ControlledObservedGame.WellFoundedTwoPlayerHypotheses
example := @ExtensiveGame.ControlledObservedGame.BackwardInductionData
example := @ExtensiveGame.ControlledObservedGame.backwardWinner
example := @ExtensiveGame.ControlledObservedGame.backwardStrategy
open ExtensiveGame.ControlledObservedGame in
example := @WellFoundedTwoPlayerHypotheses.isTwoPlayerDetermined
example := @Arena.WinningConditionFrom.PrefixDecision
example := @ExtensiveGame.ObservedGame.HasPathwiseWinningStrategy
example := @ExtensiveGame.ObservedGame.hasPathwiseWinningStrategy_iff_toControlled
example := @ExtensiveGame.ObservedGame.hasSomePathwiseWinningStrategy_iff_toControlled
example := @ExtensiveGame.ObservedGame.isTwoPlayerDetermined_iff_toControlled
example := @ExtensiveGame.ObservedGame.HasPureProfileExtension
example := @ExtensiveGame.ObservedGame.HasStrategicWinningStrategy
example := @ExtensiveGame.ObservedGame.EveryCompatiblePlayRealizableByPureProfile
example := @ExtensiveGame.ObservedGame.HasWinningQuasiStrategy
example := @ExtensiveGame.ObservedGame.HasSomePathwiseWinningStrategy
example := @ExtensiveGame.ObservedGame.IsTwoPlayerDetermined
example := @ExtensiveGame.ObservedGame.FiniteTwoPlayerHypotheses
example := @ExtensiveGame.ObservedGame.FiniteTwoPlayerHypotheses.isTwoPlayerDetermined

namespace Examples.ExecutableBackwardInduction

open ExtensiveGame
open ExtensiveGame.ControlledObservedGame

/-- A one-state terminal controlled game used to execute the backward winner. -/
def terminalBase : ControlledGame (Fin 2) where
  State := Unit
  Action := fun _ => (PEmpty : Type)
  next := fun _ action => nomatch action
  init := ()
  mover := fun _ => none

/-- The terminal game has no decision-information coordinates. -/
def terminalGame : ControlledObservedGame (Fin 2) where
  base := terminalBase
  InfoState := fun _ => (PEmpty : Type)
  infoAt := fun history _ hmover _ => by
    simp [terminalBase] at hmover
  InfoAction := fun _ information => nomatch information
  actionEquiv := fun history _ hmover _ => by
    simp [terminalBase] at hmover
  Observation := fun _ => Unit
  PublicObservation := Unit
  observe := fun _ _ => ()
  publicObserve := fun _ => ()
  publicOf := fun _ _ => ()
  observe_public := by simp
  infoObserve := fun _ information => nomatch information
  infoAt_observe := by
    intro history _ hmover _
    simp [terminalBase] at hmover

/-- Player zero wins the unique complete play. -/
def terminalWinningCondition : terminalGame.base.WinningCondition :=
  fun i => {_play | i = 0}

theorem terminal_isTerminal :
    terminalGame.base.isTerminal () := by
  change IsEmpty PEmpty
  infer_instance

theorem terminalHypotheses :
    terminalGame.WellFoundedTwoPlayerHypotheses
      terminalWinningCondition where
  wellFounded :=
    Arena.HasLengthBoundAt.isWellFoundedAt
      (Arena.HasLengthBoundAt.of_terminal
      (current := Arena.HistoryFrom.nil terminalBase.toArena ())
      terminal_isTerminal)
  noChance := by
    intro history hnonterminal
    exact (hnonterminal terminal_isTerminal).elim
  perfectInformation := by
    intro _ _ _ firstMover _ _ _ _
    change (none : Option (Fin 2)) = some _ at firstMover
    contradiction
  zeroSum := by
    intro _play
    change
      (((0 : Fin 2) = 0) ∧ ¬ ((1 : Fin 2) = 0)) ∨
        (¬ ((0 : Fin 2) = 0) ∧ (1 : Fin 2) = 0)
    exact Or.inl ⟨rfl, by decide⟩

/-- Decide termination immediately, return player zero and enumerate no actions. -/
def terminalData :
    terminalGame.BackwardInductionData terminalWinningCondition where
  terminalDecidable _ := isTrue terminal_isTerminal
  terminalWinner := fun _ _ => 0
  terminalWinner_mem := by
    intro _ _
    rfl
  actions := fun _ => []
  actions_complete := by
    intro history action
    exact nomatch action
  representative := fun _ information => nomatch information.1

/-- Executable regression: the backward recursion computes player zero as
the winner of the terminal game. -/
example :
    backwardWinner terminalHypotheses terminalData
        (Arena.HistoryFrom.nil terminalBase.toArena ()) = 0 := by
  exact backwardWinner_eq_of_terminal terminalHypotheses terminalData _ terminal_isTerminal

end Examples.ExecutableBackwardInduction

-- Former names, private helpers and deferred interfaces must stay unpublished.
run_cmd do
  let env ← Lean.getEnv
  for reserved in [
      `ExtensiveGame.ObservedGame.HasWinningStrategy,
      `ExtensiveGame.ObservedGame.WinningStrategies,
      `ExtensiveGame.ObservedGame.IsDetermined,
      `ExtensiveGame.ObservedGame.isDetermined_of_hasWinningStrategy,
      `ExtensiveGame.ObservedGame.isDetermined_iff_isTwoPlayerDetermined,
      `ExtensiveGame.ObservedGame.not_both_haveWinningStrategy] do
    if env.contains reserved then
      throwError "Unexpected public name {reserved}"
  -- PreservationImportBoundary and RandomTermination exercise the broader imports.
  for name in [
      `Arena.pathLaw,
      `ExtensiveGame.ControlledObservedGame.CompletePathLawSemantics] do
    if env.contains name then
      throwError "Unexpected import of {name}"
