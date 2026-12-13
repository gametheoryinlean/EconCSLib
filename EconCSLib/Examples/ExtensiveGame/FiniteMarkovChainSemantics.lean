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

/-- The original geometric first-hit law has mean reward seven and duration two,
now obtained from the automatic solver without a caller-supplied block bound. -/
theorem geometric_autoExpectations :
    let C := Regression.geometric
    let μ := Measure.sum fun p : ℕ × Fin 1 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 1, (C.reward p.2 : ℝ) ∂μ) = 7 ∧
      (∫ p : ℕ × Fin 1, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 2 := by
  simpa using Regression.geometric.autoSolve_integrals Regression.automatic_checks.1
    0 7 2 Regression.geometric_autoResult

/-- Signed terminal rewards integrate to one under the original first-hit law;
the mean actual duration is two. -/
theorem twoRewards_autoExpectations :
    let C := Regression.twoRewards
    let μ := Measure.sum fun p : ℕ × Fin 2 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 2, (C.reward p.2 : ℝ) ∂μ) = 1 ∧
      (∫ p : ℕ × Fin 2, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 2 := by
  simpa using Regression.twoRewards.autoSolve_integrals Regression.automatic_checks.2.1
    0 1 2 Regression.twoRewards_autoResult

/-- Automatic certification of delayed absorption yields the original reward
integral seven and actual duration integral three. -/
theorem delayed_autoExpectations :
    let C := Regression.delayed
    let μ := Measure.sum fun p : ℕ × Fin 1 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 1, (C.reward p.2 : ℝ) ∂μ) = 7 ∧
      (∫ p : ℕ × Fin 1, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 3 := by
  simpa using Regression.delayed.autoSolve_integrals Regression.automatic_checks.2.2.1
    0 7 3 Regression.delayed_autoResult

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

section Terminal

variable {n m : ℕ} (C : Chain n m)

/-- An already terminal initial state has its original reward and zero duration;
its one-step law is absorbing and its time-zero law is a Dirac probability. -/
theorem terminal_semantics (a : Fin m) :
    C.step (.inr a) = FiniteLaw.pure (.inr a) ∧
    (∫ b : Fin m, (C.reward b : ℝ) ∂Measure.dirac a) = (C.reward a : ℝ) ∧
    (∫ _ : Fin m, (0 : ℝ) ∂Measure.dirac a) = 0 := by
  simp [step]

/-- For any chain accepted by the solver, a terminal start returns its
Dirac reward integral and zero elapsed time, even with transient states. -/
theorem autoSolve_terminal_integrals (h : C.autoCheck = true) (a : Fin m) :
    C.autoSolve.map (fun vt => ((vt.1 (.inr a) : ℝ), (vt.2 (.inr a) : ℝ))) =
      .ok ((∫ b : Fin m, (C.reward b : ℝ) ∂Measure.dirac a),
        ∫ _ : Fin m, (0 : ℝ) ∂Measure.dirac a) := by
  obtain ⟨v, t, hs, _⟩ := C.autoSolve_correct h
  obtain ⟨_, hr, ht⟩ := terminal_semantics C a
  rw [hs, hr, ht]
  simp [Except.map]

end Terminal

/-- A concrete consumer of the general semantic theorem: the state without
one-step absorption really has value seven and expected hitting time three. -/
theorem delayed_expectations :
    let C := Regression.delayed
    let μ := Measure.sum fun p : ℕ × Fin 1 =>
      ENNReal.ofReal (C.hit p.1 0 p.2 : ℝ) • Measure.dirac p
    (∫ p : ℕ × Fin 1, (C.reward p.2 : ℝ) ∂μ) = 7 ∧
      (∫ p : ℕ × Fin 1, ((p.1 + 1 : ℕ) : ℝ) ∂μ) = 3 := by
  have hb : Regression.delayed.admissible 2 (1 / 2) = true := by
    norm_num [admissible, Q, Regression.delayed, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨v, t, hs, _, _, _, _, hsemantic⟩ := Regression.delayed.solve_correct hb
  have hv : v 0 = 7 ∧ t 0 = 3 := by
    have heq := congrArg (Except.map (fun vt => (vt.1 (.inl 0), vt.2 (.inl 0)))) hs
    rw [Regression.delayed_result] at heq
    simpa only [Except.map, Sum.elim_inl, Except.ok.injEq, Prod.mk.injEq, eq_comm] using heq
  obtain ⟨_, _, _, he, ht⟩ := hsemantic 0
  exact ⟨he.trans (by exact_mod_cast hv.1), ht.trans (by exact_mod_cast hv.2)⟩

end Examples.ExtensiveGame.FiniteMarkovChain.Chain
