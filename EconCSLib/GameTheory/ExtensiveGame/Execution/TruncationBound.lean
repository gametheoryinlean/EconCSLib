/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Truncation
public import EconCSLib.Math.Probability.FiniteLaw.Bounds

/-!
# Certified finite-horizon truncation errors

A bound on absolute terminal payoffs makes the computed radius valid for
every later finite horizon. The proof splits execution at the estimated
horizon. Terminal histories retain their payoffs, so only unfinished mass
can contribute to the error. No termination hypothesis is needed.
-/

@[expose] public section

namespace Arena.StochasticHistoryPolicy

variable {A : Arena} {start : A.State}
variable [(state : A.State) → Decidable (A.IsTerminal state)]

/-- The estimate at any horizon encloses the stopped expected payoff at
every later finite horizon, provided the terminal payoff bound is valid. -/
theorem truncationEstimate_error (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (payoff : A.HistoryFrom start → ℚ)
    (bound : ℚ≥0)
    (hbound : ∀ history, A.IsTerminal history.1 → |payoff history| ≤ (bound : ℚ))
    {horizon later : ℕ} (hle : horizon ≤ later) :
    |policy.stoppedExpectedPayoffFrom current later payoff -
      (policy.truncationEstimate current payoff bound horizon).1| ≤
      ((policy.truncationEstimate current payoff bound horizon).2 : ℚ) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [truncationEstimate, Arena.unfinishedMass, stoppedExpectedPayoffFrom,
    expectedHistoryPayoffFrom, A.stochasticHistoryLawFrom_add policy current horizon extra,
    FiniteLaw.expectRat_bind, NNRat.cast_mul]
  apply FiniteLaw.abs_expectRat_sub_le
  intro history
  by_cases ht : A.IsTerminal history.1
  · simp [A.stochasticHistoryLawFrom_of_terminal policy history ht, ht]
  · rw [ite_eq_right ht, sub_zero, ite_eq_left (decide_eq_true ht)]
    apply FiniteLaw.abs_expectRat_le
    intro final
    split
    · exact hbound _ ‹_›
    · simp

/-- A successful search certifies its center for every later finite horizon,
with absolute error at most the returned radius and hence within tolerance. -/
theorem searchTruncation_error (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (payoff : A.HistoryFrom start → ℚ)
    (bound : ℚ≥0)
    (hbound : ∀ history, A.IsTerminal history.1 → |payoff history| ≤ (bound : ℚ))
    {tolerance : ℚ≥0} {budget horizon later : ℕ} {center : ℚ} {radius : ℚ≥0}
    (hsearch : policy.searchTruncation current payoff bound tolerance budget =
      some (horizon, center, radius)) (hle : horizon ≤ later) :
    |policy.stoppedExpectedPayoffFrom current later payoff - center| ≤ (radius : ℚ) ∧
      radius ≤ tolerance := by
  obtain ⟨_, heq, hradius⟩ := policy.searchTruncation_sound current payoff bound tolerance
    budget horizon center radius hsearch
  have h := policy.truncationEstimate_error current payoff bound hbound hle
  rw [heq] at h
  exact ⟨h, hradius⟩

end Arena.StochasticHistoryPolicy
