/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationAgreement

/-!
# Terminal agreement for a one-action game

The only move leads immediately to the terminal state. Reading just the most
recent action loses that move on the next padding step, despite a zero
unfinished-mass radius. Reading the first transition keeps the payoff stable.
-/

namespace Examples.TerminalAgreement

open KernelArena

/-- The unique move from `false` ends the game at `true`. -/
@[expose] public def arena : KernelArena where
  State := Bool
  Action
    | false => Unit
    | true => Empty
  next := fun _ _ => FiniteLaw.pure true

private instance terminal (s : arena.State) : Decidable (IsEmpty (arena.Action s)) := by
  change Bool at s
  cases s
  · exact isFalse fun h => h.false ()
  · exact isTrue ⟨Empty.elim⟩

private def choice : arena.Policy := by
  intro s h
  change Bool at s
  cases s
  · exact FiniteLaw.pure ()
  · exact (h ⟨Empty.elim⟩).elim

private def policy : arena.EventHistoryPolicy :=
  choice.toStateHistoryPolicy.toEventHistoryPolicy

private def root : arena.EventPrefix 0 := EventPrefix.initial false

private def credit (e : arena.PathEvent) : ℚ :=
  match e.action with
  | .inl _ => 0
  | .inr _ => 1

private def latestOnly : arena.EventContinuationPayoff 0 :=
  fun _ h => credit h.latest

example : policy.truncationEstimateFrom 0 root latestOnly 1 1 = (1, 0) := by decide +kernel
example : policy.truncationEstimateFrom 0 root latestOnly 1 2 = (0, 0) := by decide +kernel

example : ¬ latestOnly.TerminalAgreement 1 := by
  intro cert
  have h := policy.abs_stoppedCenterFrom_sub_le root cert (first := 1) (later := 2) (by decide)
  exact (by decide +kernel :
    ¬ |policy.stoppedCenterFrom 0 root latestOnly 2 -
      policy.stoppedCenterFrom 0 root latestOnly 1| ≤
        (policy.truncationRadiusFrom 0 root 1 1 : ℚ)) h

private def retained : arena.EventContinuationPayoff 0
  | 0, _ => 0
  | _ + 1, h => credit (h ⟨1, by omega⟩)

private theorem agrees : retained.TerminalAgreement 1 := by
  constructor
  · intro k h _
    cases k
    · simp [retained]
    · simp only [retained, credit]
      split <;> simp
  · intro k h _
    cases k with
    | zero =>
      change credit (h.snoc (PathEvent.initial h.latestState)).latest = 0
      rw [EventPrefix.latest_snoc]
      rfl
    | succ k =>
      let i : Fin (0 + (k + 1) + 1) := ⟨1, by omega⟩
      change credit ((h.snoc (PathEvent.initial h.latestState)) i.castSucc) = credit (h i)
      unfold EventPrefix.snoc
      rw [Fin.snoc_castSucc]

-- Successful zero-tolerance search certifies every later finite cutoff.
example (n : ℕ) (hle : 1 ≤ n) : policy.stoppedCenterFrom 0 root retained n = 1 := by
  have found : policy.searchTruncationFrom 0 root retained 1 0 2 = some (1, 1, 0) := by
    decide +kernel
  have h := policy.abs_stoppedCenterFrom_sub_le_of_search root agrees found hle
  simpa [abs_nonpos_iff, sub_eq_zero] using h

end Examples.TerminalAgreement
