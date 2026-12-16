/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable rational interval oracles

This module provides the arithmetic foundation for effective probability
interfaces. Intervals are Mathlib's `NonemptyInterval ℚ`, whose sum,
negation, difference and `length` are already executable. A `RatOracle`
returns such an interval at every positive rational tolerance, and its
contract bounds the interval length by the requested tolerance. The oracle
alone does not say which value it approximates: `RatOracle.Encloses` states
that one rational value lies in every answer, and a separate semantic layer
states the same for a real value.

All definitions here are executable and use exact rational arithmetic.
There is deliberately no dependency on measures, kernels, integration, or
real-valued semantics.

The oracle operations split an addition or subtraction tolerance equally
between their two inputs. Scaling a nonzero oracle queries its input at
`tolerance / |factor|`; scaling by zero returns the exact zero oracle.
-/

@[expose] public section

namespace EffectiveProbability

/-- Scale a rational interval, reversing its endpoints when the factor is
negative. Mathlib's interval multiplication does not cover signed factors. -/
def scaleInterval (factor : ℚ) (interval : NonemptyInterval ℚ) : NonemptyInterval ℚ :=
  if hfactor : 0 ≤ factor then
    ⟨(factor * interval.fst, factor * interval.snd),
      mul_le_mul_of_nonneg_left interval.fst_le_snd hfactor⟩
  else
    ⟨(factor * interval.snd, factor * interval.fst),
      mul_le_mul_of_nonpos_left interval.fst_le_snd (le_of_lt (lt_of_not_ge hfactor))⟩

/-- A nonnegative factor scales the lower endpoint. -/
@[simp]
theorem scaleInterval_fst_of_nonneg (interval : NonemptyInterval ℚ) {factor : ℚ}
    (hfactor : 0 ≤ factor) :
    (scaleInterval factor interval).fst = factor * interval.fst := by
  simp [scaleInterval, hfactor]

/-- A nonnegative factor scales the upper endpoint. -/
@[simp]
theorem scaleInterval_snd_of_nonneg (interval : NonemptyInterval ℚ) {factor : ℚ}
    (hfactor : 0 ≤ factor) :
    (scaleInterval factor interval).snd = factor * interval.snd := by
  simp [scaleInterval, hfactor]

/-- A negative factor sends the upper endpoint to the lower one. -/
@[simp]
theorem scaleInterval_fst_of_neg (interval : NonemptyInterval ℚ) {factor : ℚ}
    (hfactor : factor < 0) :
    (scaleInterval factor interval).fst = factor * interval.snd := by
  simp [scaleInterval, not_le.mpr hfactor]

/-- A negative factor sends the lower endpoint to the upper one. -/
@[simp]
theorem scaleInterval_snd_of_neg (interval : NonemptyInterval ℚ) {factor : ℚ}
    (hfactor : factor < 0) :
    (scaleInterval factor interval).snd = factor * interval.fst := by
  simp [scaleInterval, not_le.mpr hfactor]

/-- Scaling multiplies the length by the absolute value of the factor. -/
@[simp]
theorem length_scaleInterval (factor : ℚ) (interval : NonemptyInterval ℚ) :
    (scaleInterval factor interval).length = |factor| * interval.length := by
  by_cases hfactor : 0 ≤ factor
  · simp [scaleInterval, NonemptyInterval.length, hfactor, abs_of_nonneg hfactor]
    ring
  · have hnegative : factor < 0 := lt_of_not_ge hfactor
    simp [scaleInterval, NonemptyInterval.length, hfactor, abs_of_neg hnegative]
    ring

/-- Rational scaling preserves interval membership. -/
theorem mul_mem_scaleInterval {interval : NonemptyInterval ℚ} {value : ℚ}
    (hvalue : value ∈ interval) (factor : ℚ) :
    factor * value ∈ scaleInterval factor interval := by
  rw [NonemptyInterval.mem_def] at hvalue ⊢
  by_cases hfactor : 0 ≤ factor
  · rw [scaleInterval_fst_of_nonneg interval hfactor,
      scaleInterval_snd_of_nonneg interval hfactor]
    exact ⟨mul_le_mul_of_nonneg_left hvalue.1 hfactor,
      mul_le_mul_of_nonneg_left hvalue.2 hfactor⟩
  · have hnegative : factor < 0 := lt_of_not_ge hfactor
    rw [scaleInterval_fst_of_neg interval hnegative,
      scaleInterval_snd_of_neg interval hnegative]
    exact ⟨mul_le_mul_of_nonpos_left hvalue.2 hnegative.le,
      mul_le_mul_of_nonpos_left hvalue.1 hnegative.le⟩

/-- An executable oracle returning an interval of length at most every
requested positive rational tolerance. Which mathematical value the oracle
represents is intentionally specified outside this data structure. -/
structure RatOracle where
  /-- Query the oracle at a positive rational tolerance. -/
  query : (tolerance : ℚ) → 0 < tolerance → NonemptyInterval ℚ
  /-- Every returned interval is at most as long as requested. -/
  query_length_le : ∀ tolerance hpositive,
    (query tolerance hpositive).length ≤ tolerance

namespace RatOracle

/-- A purely rational correctness predicate: every query contains `value`.
The semantic compatibility layer supplies the analogous real-valued
representation predicate. -/
def Encloses (oracle : RatOracle) (value : ℚ) : Prop :=
  ∀ tolerance hpositive, value ∈ oracle.query tolerance hpositive

/-- The constant oracle for an exact rational value. -/
def exact (value : ℚ) : RatOracle where
  query := fun _ _ => NonemptyInterval.pure value
  query_length_le := by
    intro tolerance hpositive
    simpa using hpositive.le

/-- Negate every interval returned by an oracle. -/
def neg (oracle : RatOracle) : RatOracle where
  query := fun tolerance hpositive => -oracle.query tolerance hpositive
  query_length_le := by
    intro tolerance hpositive
    simpa using oracle.query_length_le tolerance hpositive

/-- Add two oracles, assigning half of the requested tolerance to each
operand. -/
def add (left right : RatOracle) : RatOracle where
  query := fun tolerance hpositive =>
    left.query (tolerance / 2) (half_pos hpositive) +
      right.query (tolerance / 2) (half_pos hpositive)
  query_length_le := by
    intro tolerance hpositive
    rw [NonemptyInterval.length_add]
    have hleft := left.query_length_le (tolerance / 2) (half_pos hpositive)
    have hright := right.query_length_le (tolerance / 2) (half_pos hpositive)
    linarith

/-- Subtract two oracles, assigning half of the requested tolerance to each
operand. -/
def sub (left right : RatOracle) : RatOracle where
  query := fun tolerance hpositive =>
    left.query (tolerance / 2) (half_pos hpositive) -
      right.query (tolerance / 2) (half_pos hpositive)
  query_length_le := by
    intro tolerance hpositive
    rw [NonemptyInterval.length_sub]
    have hleft := left.query_length_le (tolerance / 2) (half_pos hpositive)
    have hright := right.query_length_le (tolerance / 2) (half_pos hpositive)
    linarith

/-- Scale an oracle. A nonzero factor rescales the input tolerance by its
absolute value; a zero factor returns exact zero without querying the input. -/
def scale (factor : ℚ) (oracle : RatOracle) : RatOracle :=
  if hfactor : factor = 0 then exact 0
  else
    { query := fun tolerance hpositive =>
        scaleInterval factor
          (oracle.query (tolerance / |factor|) (div_pos hpositive (abs_pos.mpr hfactor)))
      query_length_le := by
        intro tolerance hpositive
        rw [length_scaleInterval]
        calc
          |factor| *
              (oracle.query (tolerance / |factor|)
                (div_pos hpositive (abs_pos.mpr hfactor))).length ≤
              |factor| * (tolerance / |factor|) :=
            mul_le_mul_of_nonneg_left
              (oracle.query_length_le (tolerance / |factor|)
                (div_pos hpositive (abs_pos.mpr hfactor))) (abs_nonneg factor)
          _ = tolerance := by
            field_simp }

@[simp]
theorem exact_query (value tolerance : ℚ) (hpositive : 0 < tolerance) :
    (exact value).query tolerance hpositive = NonemptyInterval.pure value :=
  rfl

@[simp]
theorem neg_query (oracle : RatOracle) (tolerance : ℚ)
    (hpositive : 0 < tolerance) :
    oracle.neg.query tolerance hpositive = -oracle.query tolerance hpositive :=
  rfl

@[simp]
theorem add_query (left right : RatOracle) (tolerance : ℚ)
    (hpositive : 0 < tolerance) :
    (left.add right).query tolerance hpositive =
      left.query (tolerance / 2) (half_pos hpositive) +
        right.query (tolerance / 2) (half_pos hpositive) :=
  rfl

@[simp]
theorem sub_query (left right : RatOracle) (tolerance : ℚ)
    (hpositive : 0 < tolerance) :
    (left.sub right).query tolerance hpositive =
      left.query (tolerance / 2) (half_pos hpositive) -
        right.query (tolerance / 2) (half_pos hpositive) :=
  rfl

@[simp]
theorem scale_zero (oracle : RatOracle) : oracle.scale 0 = exact 0 := by
  simp [RatOracle.scale]

/-- A nonzero scale query uses the rescaled input tolerance. -/
theorem scale_query_of_ne (oracle : RatOracle) {factor tolerance : ℚ}
    (hfactor : factor ≠ 0) (hpositive : 0 < tolerance) :
    (oracle.scale factor).query tolerance hpositive =
      scaleInterval factor
        (oracle.query (tolerance / |factor|) (div_pos hpositive (abs_pos.mpr hfactor))) := by
  simp [RatOracle.scale, hfactor]

/-- The exact rational oracle encloses its value. -/
theorem exact_encloses (value : ℚ) : (exact value).Encloses value := by
  intro tolerance hpositive
  exact NonemptyInterval.mem_pure_self value

/-- Correct rational enclosure is preserved by oracle negation. -/
theorem Encloses.neg {oracle : RatOracle} {value : ℚ}
    (hvalue : oracle.Encloses value) :
    oracle.neg.Encloses (-value) := by
  intro tolerance hpositive
  exact NonemptyInterval.neg_mem_neg _ _ (hvalue tolerance hpositive)

/-- Correct rational enclosure is preserved by oracle addition. -/
theorem Encloses.add {left right : RatOracle} {x y : ℚ}
    (hx : left.Encloses x) (hy : right.Encloses y) :
    (left.add right).Encloses (x + y) := by
  intro tolerance hpositive
  have hx' := NonemptyInterval.mem_def.mp (hx (tolerance / 2) (half_pos hpositive))
  have hy' := NonemptyInterval.mem_def.mp (hy (tolerance / 2) (half_pos hpositive))
  exact NonemptyInterval.mem_def.mpr ⟨add_le_add hx'.1 hy'.1, add_le_add hx'.2 hy'.2⟩

/-- Correct rational enclosure is preserved by oracle subtraction. -/
theorem Encloses.sub {left right : RatOracle} {x y : ℚ}
    (hx : left.Encloses x) (hy : right.Encloses y) :
    (left.sub right).Encloses (x - y) := by
  intro tolerance hpositive
  exact NonemptyInterval.sub_mem_sub _ _
    (hx (tolerance / 2) (half_pos hpositive)) (hy (tolerance / 2) (half_pos hpositive))

/-- Correct rational enclosure is preserved by oracle scaling. -/
theorem Encloses.scale {oracle : RatOracle} {value : ℚ}
    (hvalue : oracle.Encloses value) (factor : ℚ) :
    (oracle.scale factor).Encloses (factor * value) := by
  intro tolerance hpositive
  by_cases hfactor : factor = 0
  · subst factor
    simpa using NonemptyInterval.mem_pure_self (0 : ℚ)
  · rw [scale_query_of_ne oracle hfactor hpositive]
    exact mul_mem_scaleInterval
      (hvalue (tolerance / |factor|) (div_pos hpositive (abs_pos.mpr hfactor))) factor

end RatOracle

end EffectiveProbability
