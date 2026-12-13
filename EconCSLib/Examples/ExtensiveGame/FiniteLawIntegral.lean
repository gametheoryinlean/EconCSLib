/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Exact finite expectations and their measure interpretation

This example checks that `FiniteLaw.expectRat` agrees with integration
against a finite weighted sum of Dirac measures.
The scoped notation `μ[atoms]` only abbreviates that expression in statements;
it introduces no measure-producing declaration or alternative expectation.

`measure_eventMass` and `isProbabilityMeasure` identify event probabilities and
normalization on any measurable space. For `integrable` and
`integral_eq_expectRat`, measurable singletons suffice: any real function is
integrable against a finite weighted list of Dirac measures. The ambient type
need not be finite or countable, and the utility need not be globally measurable.
`measure_eq_of_equivalent` and `integral_eq_of_equivalent` separate equality of
measures from equality of sparse atom lists.

All numerical computation remains in the existing exact rational operations.
Measure expressions and integrals occur only in theorems and proofs. The
worked examples are available through the optional examples import.
-/

@[expose] public section

open MeasureTheory

namespace Examples.ExtensiveGame.FiniteLawIntegral

open scoped FiniteLaw.MeasureNotation

section MeasureInterpretation

variable {α : Type*} [MeasurableSpace α]

/-- The interpreted measure assigns exactly the executable Boolean event
mass to each measurable event. Measurability is required for Dirac evaluation. -/
theorem measure_eventMass (law : FiniteLaw α) (event : α → Bool)
    (hevent : MeasurableSet {x | event x}) :
    μ[law.atoms] {x | event x} = (law.eventMass event : ENNReal) :=
  FiniteLaw.measure_eventMass law event hevent

/-- Normalization follows from the stored sum of atom weights; it is not an
additional certificate supplied by the caller. -/
theorem isProbabilityMeasure (law : FiniteLaw α) : IsProbabilityMeasure μ[law.atoms] :=
  FiniteLaw.measure_isProbability law

/-- Equivalent sparse laws induce equal measures. No equality decision or
measurable-singleton assumption on the outcome type is needed. -/
theorem measure_eq_of_equivalent {left right : FiniteLaw α}
    (h : left.Equivalent right) : μ[left.atoms] = μ[right.atoms] :=
  FiniteLaw.measure_eq_of_equivalent h

section Integral

variable [MeasurableSingletonClass α]

/-- Every real observable is integrable against this finite atomic measure.
Measurable singletons make it almost everywhere equal to measurable point data. -/
theorem integrable (law : FiniteLaw α) (value : α → ℝ) : Integrable value μ[law.atoms] :=
  FiniteLaw.integrable_measure law value

/-- The exact rational computation is the Bochner integral of the same utility
under the law's actual finite weighted Dirac interpretation. -/
theorem integral_eq_expectRat (law : FiniteLaw α) (value : α → ℚ) :
    (∫ x, (value x : ℝ) ∂μ[law.atoms]) = (law.expectRat value : ℝ) :=
  FiniteLaw.integral_measure_eq_expectRat law value

/-- Properties of positive atoms hold almost everywhere for the weighted Dirac measure. -/
theorem ae_of_positive (law : FiniteLaw α) (p : α → Prop)
    (hp : ∀ x, law.HasPositiveAtom x → p x) : ∀ᵐ x ∂μ[law.atoms], p x := by
  have aux (atoms : List (α × ℚ≥0))
      (h : ∀ atom ∈ atoms, atom.2 ≠ 0 → p atom.1) : ∀ᵐ x ∂μ[atoms], p x := by
    induction atoms with
    | nil => simp
    | cons atom atoms ih =>
        rw [List.foldr_cons, ae_add_measure_iff]
        refine ⟨?_, ih (fun a ha => h a (by simp [ha]))⟩
        by_cases hz : atom.2 = 0
        · simp [hz, ← ENNReal.coe_nnratCast]
        · apply Measure.ae_smul_measure
          simpa only [ae_dirac_eq, Filter.eventually_pure] using
            h atom (by simp) hz
  exact aux law.atoms (fun atom ha hz => hp atom.1 ⟨atom.2, ha, hz⟩)

end Integral

/-- The integral is unchanged by semantic equivalence of finite laws,
including reordered, duplicated, or zero-weight atoms. Equality of measures
suffices here, without any measurable-singleton assumption. -/
theorem integral_eq_of_equivalent {left right : FiniteLaw α}
    (h : left.Equivalent right) (value : α → ℚ) :
    (∫ x, (value x : ℝ) ∂μ[left.atoms]) =
      ∫ x, (value x : ℝ) ∂μ[right.atoms] :=
  FiniteLaw.integral_measure_eq_of_equivalent h value

end MeasureInterpretation

section Regression

/-- Use the discrete σ-algebra for the finite-law interpretation. -/
local instance natMeasurableSpace : MeasurableSpace ℕ := ⊤

/-- A sparse law with a duplicated state and a zero-weight occurrence, on an
infinite ambient state type. -/
def splitLaw : FiniteLaw ℕ where
  atoms := [(2, 1 / 4), (7, 1 / 3), (2, 1 / 4), (99, 0), (11, 1 / 6)]
  normalized := by norm_num

/-- The same law with repetitions merged, the zero occurrence removed, and
the remaining atoms reordered. -/
def mergedLaw : FiniteLaw ℕ where
  atoms := [(11, 1 / 6), (2, 1 / 2), (7, 1 / 3)]
  normalized := by norm_num

/-- Signed rational payoffs on the positive support, with large and unbounded
off-support values. In particular the zero-weight occurrence has payoff 1099. -/
def payoff (state : ℕ) : ℚ :=
  if state = 2 then -3 / 2
  else if state = 7 then 5 / 2
  else if state = 11 then -1
  else state + 1000

/-- Equality of sparse representations is strictly stronger than the semantic
comparison used here: the lists even have different lengths. -/
theorem splitLaw_ne_mergedLaw : splitLaw ≠ mergedLaw := by
  intro h
  have hlength := congrArg (fun law : FiniteLaw ℕ => law.atoms.length) h
  norm_num [splitLaw, mergedLaw] at hlength

/-- Merging, deleting zero weight, and reordering preserve every rational
observable, not just the selected regression payoff. -/
theorem splitLaw_equivalent : splitLaw.Equivalent mergedLaw := by
  intro value
  change splitLaw.expectRat value = mergedLaw.expectRat value
  norm_num [FiniteLaw.expectRat, splitLaw, mergedLaw]
  ring

/-- The exact expectation is negative and nonintegral. -/
theorem splitLaw_expectRat : splitLaw.expectRat payoff = -1 / 12 := by
  norm_num [FiniteLaw.expectRat, splitLaw, payoff]

/-- Integration against the actual atom measure agrees with the executable
value; no separately supplied integral or measure certificate is used. -/
theorem splitLaw_integral : (∫ x, (payoff x : ℝ) ∂μ[splitLaw.atoms]) = -1 / 12 := by
  rw [integral_eq_expectRat, splitLaw_expectRat]
  norm_num

/-- Both occurrences of state two contribute to its event probability. -/
theorem splitLaw_duplicate_probability :
    μ[splitLaw.atoms] {2} = ((1 / 2 : ℚ≥0) : ENNReal) := by
  have h := measure_eventMass splitLaw (fun x => decide (x = 2)) (by simp)
  norm_num [FiniteLaw.eventMass, splitLaw] at h ⊢
  exact h

/-- The explicitly listed zero-weight state still has probability zero. -/
theorem splitLaw_zero_probability : μ[splitLaw.atoms] {99} = 0 := by
  simp [splitLaw, ← ENNReal.coe_nnratCast]

/-- Different sparse presentations induce the same measure, and hence all
measurable events have the same probabilities. -/
theorem splitLaw_measure_eq : μ[splitLaw.atoms] = μ[mergedLaw.atoms] :=
  measure_eq_of_equivalent splitLaw_equivalent

/-- The reordered and merged presentation has the same analytic expectation. -/
theorem mergedLaw_integral : (∫ x, (payoff x : ℝ) ∂μ[mergedLaw.atoms]) = -1 / 12 := by
  rw [← integral_eq_of_equivalent splitLaw_equivalent payoff]
  exact splitLaw_integral

end Regression

end Examples.ExtensiveGame.FiniteLawIntegral
