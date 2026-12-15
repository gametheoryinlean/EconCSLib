/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.LimitNash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary regression for finite-to-infinite Nash on declared roots

A horizon-dependent, nonconstant finite payoff strictly selects one strategy
at every horizon, while an unrelated infinite payoff strictly selects the other.
This deliberately degenerate witness shows only that finite-to-infinite
transfer of Nash optimality on declared roots needs some convergence
hypothesis: the finite payoffs diverge and say nothing about the infinite
one. `tests/GameFormLimit.lean` contains a sharper family whose payoffs
converge at every declared root but not uniformly.
-/

@[expose] public section

namespace Examples.LimitBoundary

/-- One-player family used to expose the missing-convergence boundary. -/
def boundaryForm : IndexedContinuationGameForm (Fin 1) where
  Strategy := fun _ => Bool
  Horizon := ℕ
  Root := Unit
  IsDeclaredRoot := fun _ => True
  Outcome := Bool
  outcome := fun _ _ profile => profile 0

/-- Every finite evaluator strictly favors `false`, with a horizon-dependent
margin. -/
def finitePayoff
    (n : ℕ) (root : Unit) (profile : (i : Fin 1) → Bool)
    (_ : Fin 1) : ℝ :=
  let outcome : Bool := boundaryForm.outcome n root profile
  if outcome = true then -((n : ℝ) + 1) else (n : ℝ) + 1

/-- The infinite evaluator reverses the preference and strictly favors
`true`. -/
def infinitePayoff
    (root : Unit) (profile : (i : Fin 1) → Bool)
    (_ : Fin 1) : ℝ :=
  let outcome : Bool := boundaryForm.outcome (0 : ℕ) root profile
  if outcome = true then 1 else 0

/-- Candidate profile selected by every finite evaluator. -/
def finiteWinner : Fin 1 → Bool :=
  fun _ => false

/-- The candidate is Nash on every declared root for every finite evaluator. -/
theorem finiteWinner_isNashOnRoots_at_every_horizon :
    ∀ n,
      boundaryForm.IsNashOnRootsForPayoff
        (finitePayoff n) finiteWinner := by
  intro n root hroot i deviation
  have hi : i = 0 := Fin.eq_zero i
  subst i
  cases deviation
  · simp [finitePayoff, finiteWinner, boundaryForm, Function.update]
  · simp [finitePayoff, finiteWinner, boundaryForm, Function.update]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- The same candidate is not Nash on the declared root for the unrelated
infinite evaluator. -/
theorem finiteWinner_not_infiniteNashOnRoots :
    ¬ boundaryForm.IsNashOnRootsForPayoff
        infinitePayoff finiteWinner := by
  intro h
  have hdeviation := h () trivial 0 true
  change (1 : ℝ) ≤ 0 at hdeviation
  exact one_pos.not_ge hdeviation

/-- Finite-index Nash on every declared root does not imply its infinite-payoff
counterpart without a convergence hypothesis relating the payoff families. -/
theorem finiteNashOnRoots_does_not_imply_infiniteNashOnRoots :
    ¬ ((∀ n,
          boundaryForm.IsNashOnRootsForPayoff
            (finitePayoff n) finiteWinner) →
        boundaryForm.IsNashOnRootsForPayoff
          infinitePayoff finiteWinner) := by
  intro himp
  exact
    finiteWinner_not_infiniteNashOnRoots
      (himp finiteWinner_isNashOnRoots_at_every_horizon)

/-- No error function certifies uniform convergence for the finite winner:
at horizon `n`, already its own payoff misses the infinite payoff by `n + 1`. -/
theorem no_uniform_deviation_convergence (error : ℕ → ℝ) :
    ¬ boundaryForm.UniformDeviationConvergenceAt Filter.atTop
      finitePayoff infinitePayoff finiteWinner error := by
  rintro ⟨htendsto, hbound⟩
  obtain ⟨n, hn, hbound⟩ :=
    ((htendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and hbound).exists
  have h := hbound () trivial 0 false
  change |(n : ℝ) + 1 - 0| ≤ error n at h
  rw [sub_zero] at h
  exact hn.not_ge ((show (1 : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_left
    (Nat.cast_nonneg n)).trans ((le_abs_self _).trans h))

end Examples.LimitBoundary
