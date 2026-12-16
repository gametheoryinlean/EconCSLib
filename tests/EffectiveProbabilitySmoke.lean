/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.Math.Probability.Effective
meta import EconCSLib.Math.Probability.Effective
import Lean.Elab.Command
import Mathlib.Tactic.NormNum

/-!
# Measure-free probability queries

Check both endpoints of exact and positive-length rational intervals.
Only the executable aggregate is in scope.
-/

open EffectiveProbability EffectiveProbability.UniformUnitInterval

run_cmd do
  let env ← Lean.getEnv
  for entry in env.header.modules do
    if (`Mathlib.MeasureTheory).isPrefixOf entry.module ||
        (`Mathlib.Probability).isPrefixOf entry.module ||
        (`EconCSLib.GameTheory).isPrefixOf entry.module ||
        (`EconCSLib.Examples).isPrefixOf entry.module then
      throwError "Unexpected effective probability dependency {entry.module}"

private def middle : EventCode := [(1/4, 3/4)]

private def observable : SimpleObservable EventCode :=
  .add (.const 1) (.scale 2 (.indicator middle))

private def endpoints (oracle : RatOracle) : ℚ × ℚ :=
  let result := oracle.query (1/100) (by norm_num)
  (result.fst, result.snd)

#guard endpoints (law.mass middle) = (1/2, 1/2)
#guard expectRat observable = 2
#guard endpoints (law.expect observable) = (2, 2)

private def source : EffectiveLaw Unit where
  mass _ := RatOracle.exact 1

#guard endpoints ((source.bind (kernel Unit)).mass middle) = (1/2, 1/2)
#guard endpoints ((source.bind (kernel Unit)).expect observable) = (2, 2)

-- A singleton answer would hide errors in endpoint reversal and tolerance splitting.
private def halfMass : RatOracle where
  query ε h := ⟨(1/2, 1/2 + ε), le_add_of_nonneg_right h.le⟩
  query_length_le := by intro ε _; simp [NonemptyInterval.length]

example : halfMass.Encloses (1/2) :=
  fun _ h => NonemptyInterval.mem_def.mpr ⟨le_rfl, le_add_of_nonneg_right h.le⟩

#guard endpoints (halfMass.scale (-2)) = (-101/100, -1)
#guard endpoints (halfMass.scale 0) = (0, 0)
#guard endpoints (halfMass.sub halfMass) = (-1/200, 1/200)

-- Length alone permits disjoint answers to two queries.
private def drifting : RatOracle where
  query ε _ := NonemptyInterval.pure ε
  query_length_le := by intro ε h; simpa using h.le

example : ¬ ∃ q, drifting.Encloses q := by
  rintro ⟨q, h⟩
  have h₁ : 1 ≤ q := (NonemptyInterval.mem_def.mp (h 1 (by norm_num))).1
  have h₂ : q ≤ 1/2 := (NonemptyInterval.mem_def.mp (h (1/2) (by norm_num))).2
  exact (by norm_num : ¬ (1 : ℚ) ≤ 1/2) (h₁.trans h₂)
