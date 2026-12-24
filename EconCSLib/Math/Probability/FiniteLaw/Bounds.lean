/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw.Core
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Bounds on exact rational expectations

If two observables agree outside an event, their expectations differ by at
most the event mass times a bound on the pointwise error inside the event.
The estimate uses the stored weights directly, including repeated outcomes.
-/

@[expose] public section

namespace FiniteLaw

variable {α : Type*}

/-- A local error bound multiplied by the probability of the affected event
bounds the absolute error in the rational expectation. -/
theorem abs_expectRat_sub_le (law : FiniteLaw α) (f g : α → ℚ)
    (event : α → Bool) (bound : ℚ≥0)
    (h : ∀ x, |f x - g x| ≤ if event x then (bound : ℚ) else 0) :
    |law.expectRat f - law.expectRat g| ≤ (bound : ℚ) * (law.eventMass event : ℚ) := by
  unfold expectRat eventMass
  induction law.atoms with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, NNRat.cast_add, mul_add]
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [← mul_sub, abs_mul, abs_of_nonneg (NNRat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (h a.1) (NNRat.cast_nonneg _)).trans ?_
    cases he : event a.1 <;> simp [mul_comm]

/-- A rational observable bounded in absolute value has the same absolute
bound in expectation. -/
theorem abs_expectRat_le (law : FiniteLaw α) (f : α → ℚ) (bound : ℚ≥0)
    (h : ∀ x, |f x| ≤ (bound : ℚ)) : |law.expectRat f| ≤ (bound : ℚ) := by
  have hmass : law.eventMass (fun _ => true) = 1 := by
    simpa [eventMass] using law.normalized
  simpa [hmass] using law.abs_expectRat_sub_le f (fun _ => 0) (fun _ => true) bound
    (by simpa using h)

end FiniteLaw
