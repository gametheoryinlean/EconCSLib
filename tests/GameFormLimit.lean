/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import EconCSLib.Examples.GameForm.LimitBoundary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From indexed outcomes to limiting Nash inequalities

Reuse one negative example, then prove transfer with a vanishing bonus.
A growing family of roots separates pointwise from uniform convergence.
-/

namespace GameFormLimit

open Examples.LimitBoundary

-- The bridge works for any index type and root-dependent real utility.
example {N : Type*} [d : DecidableEq N] (G : IndexedContinuationGameForm N)
    (u : G.Root → G.Outcome → N → ℝ) (n : G.Horizon) (s : G.Profile) :
    G.IsNashOnRootsAt u n s ↔
      G.IsNashOnRootsForPayoff (fun r t => u r (G.outcome n r t)) s :=
  @IndexedContinuationGameForm.isNashOnRootsAt_iff_forPayoff N d G u n s

-- Keep the negative result and use exactly the same form in the positive case.
example : ¬ boundaryForm.IsNashOnRootsForPayoff infinitePayoff finiteWinner :=
  finiteWinner_not_infiniteNashOnRoots

/-- Give the winning outcome an extra reward which vanishes as the horizon grows. -/
private def outcomePayoff (bonus : ℕ → ℝ) (n : ℕ) (root : Unit)
    (profile : (i : Fin 1) → Bool) (_ : Fin 1) : ℝ :=
  let won : Bool := boundaryForm.outcome n root profile
  if won then 1 + bonus n else 0

private lemma payoff_error (bonus : ℕ → ℝ) (n : ℕ) (hn : 0 ≤ bonus n)
    (root : Unit) (profile : (i : Fin 1) → Bool) (i : Fin 1) :
    |outcomePayoff bonus n root profile i - infinitePayoff root profile i| ≤ bonus n := by
  cases h : profile 0 <;>
    simp [outcomePayoff, boundaryForm, infinitePayoff, h, abs_of_nonneg hn, hn]

-- The declared root is inhabited and switching to false forfeits the entire reward.
example : boundaryForm.IsNashOnRootsForPayoff infinitePayoff (fun _ => true) := by
  let bonus : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hbonus (n : ℕ) : 0 ≤ bonus n := by unfold bonus; positivity
  apply boundaryForm.isNashOnRootsForInfinitePayoff_of_uniformDeviationConvergence
    (l := Filter.atTop)
    (outcomePayoff bonus) infinitePayoff _ bonus
  · refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall ?_⟩
    intro n root _ i deviation
    exact payoff_error bonus n (hbonus n) root _ i
  · refine Filter.Eventually.of_forall fun n => ?_
    let u : Unit → Bool → Fin 1 → ℝ := fun _ b _ => if b then 1 + bonus n else 0
    apply (boundaryForm.isNashOnRootsAt_iff_forPayoff u n (fun _ => true)).mp
    intro root _ i deviation
    obtain rfl := Fin.eq_zero i
    change Bool at deviation
    cases deviation <;>
      simp [u, IndexedContinuationGameForm.atIndex, ContinuationGameForm.toGameForm,
        GameForm.deviate, boundaryForm, Function.update]
    exact add_nonneg zero_le_one (hbonus n)

/-- Only positive root indices are declared. The evaluator learns one more root per step. -/
private abbrev growingForm : IndexedContinuationGameForm (Fin 1) where
  Strategy := fun _ => Bool
  Horizon := ℕ
  Root := ℕ
  IsDeclaredRoot r := 0 < r
  Outcome := Bool
  outcome n r profile := decide (0 < r ∧ r ≤ n) && profile 0

private def truncated (n r : ℕ) (profile : growingForm.Profile) (_ : Fin 1) : ℝ :=
  if (growingForm.outcome n r profile : Bool) then 1 else 0

private def limit (_ : ℕ) (profile : growingForm.Profile) (_ : Fin 1) : ℝ :=
  if (profile 0 : Bool) then 1 else 0

private def winner : growingForm.Profile := fun _ => true

-- Each declared root eventually has its exact payoff. Root zero never does for the winner.
example : growingForm.IsNashOnRootsForPayoff limit winner := by
  apply growingForm.isNashOnRootsForInfinitePayoff_of_tendsto (l := Filter.atTop) truncated
  · intro r hr i deviation
    apply tendsto_atTop_of_eventually_const (i₀ := (r : ℕ))
    intro n hn
    change 0 < r at hr
    simp [truncated, limit, growingForm, hr, hn]
  · refine Filter.Eventually.of_forall fun n => ?_
    intro r _ i deviation
    obtain rfl := Fin.eq_zero i
    change Bool at deviation
    cases deviation <;> simp [truncated, winner, Function.update]
    split <;> norm_num

-- Even among declared roots, the payoff error at root n + 1 is always one.
example : ¬ ∃ error,
    growingForm.UniformDeviationConvergenceAt Filter.atTop truncated limit winner error := by
  rintro ⟨error, hlim, hbound⟩
  have hlarge : ∀ᶠ n in Filter.atTop, 1 ≤ error n := hbound.mono fun n hn => by
    simpa [truncated, growingForm, winner, limit] using hn (n + 1) (Nat.succ_pos n) 0 true
  exact one_pos.not_ge (ge_of_tendsto hlim hlarge)

end GameFormLimit
