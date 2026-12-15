/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Examples.ExtensiveGame.FiniteMarkovChain
public import EconCSLib.Math.Probability.FiniteMarkovChain.Semantics

/-!
# Integrals of first-hit rewards and durations

Apply the solver's semantic guarantees to the finite examples. A closed
component invalidates the global certificate even when one start absorbs.
-/

@[expose] public section

namespace Examples.ExtensiveGame.FiniteMarkovChain.Chain

open _root_.FiniteMarkovChain _root_.FiniteMarkovChain.Chain Matrix MeasureTheory

/-- The geometric first-hit law has mean reward seven and duration two, read
from the automatic solver without a caller-supplied block bound. -/
theorem geometric_autoExpectations :
    let C := Regression.geometric
    let μ := Measure.sum fun p : ℕ × Fin 1 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 1, (C.reward p.2 : ℝ) ∂μ) = 7 ∧
      (∫ p : ℕ × Fin 1, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 2 := by
  simpa using Regression.geometric.autoSolve_integrals 0 7 2 Regression.geometric_autoResult

/-- Signed terminal rewards integrate to one under the first-hit law;
the mean actual duration is two. -/
theorem twoRewards_autoExpectations :
    let C := Regression.twoRewards
    let μ := Measure.sum fun p : ℕ × Fin 2 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 2, (C.reward p.2 : ℝ) ∂μ) = 1 ∧
      (∫ p : ℕ × Fin 2, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 2 := by
  simpa using Regression.twoRewards.autoSolve_integrals 0 1 2 Regression.twoRewards_autoResult

/-- The automatic result alone certifies both integrals. This use of
`solve_integrals` needs no separate proof of the automatic check. -/
theorem delayed_autoExpectations :
    let C := Regression.delayed
    let μ := Measure.sum fun p : ℕ × Fin 1 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 1, (C.reward p.2 : ℝ) ∂μ) = 7 ∧
      (∫ p : ℕ × Fin 1, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 3 := by
  simpa using Regression.delayed.solve_integrals 0 7 3 Regression.delayed_autoResult

/-- A rejected global input can still absorb from a particular start: state
zero terminates after one transition while state one has survival identically one. -/
theorem closedClass_absorption_boundary :
    Filter.Tendsto (fun horizon => (Regression.closedClass.survival horizon 0 : ℝ))
      Filter.atTop (nhds 0) ∧ ¬ Regression.closedClass.AbsorbsAll := by
  constructor
  · apply Filter.Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ)) _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with horizon hh
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : horizon ≠ 0)
    simp [Regression.closedClass_good_start]
  · intro h
    have := Regression.closedClass.autoCheck_iff_absorbsAll.mpr h
    simp [Regression.automatic_rejections.1] at this


/-- A concrete consumer of the general semantic theorem: the state without
one-step absorption really has value seven and expected hitting time three. -/
theorem delayed_expectations :
    let C := Regression.delayed
    let μ := Measure.sum fun p : ℕ × Fin 1 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 1, (C.reward p.2 : ℝ) ∂μ) = 7 ∧
      (∫ p : ℕ × Fin 1, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 3 := by
  simpa using Regression.delayed.solve_integrals (k := 2) (c := 1 / 2)
    0 7 3 Regression.delayed_result

end Examples.ExtensiveGame.FiniteMarkovChain.Chain
