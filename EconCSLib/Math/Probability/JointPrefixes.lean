/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Probability laws on sequences

`ProbabilityMeasure.ext_iff_map_frestrictLe` compares laws by their joint
initial prefixes. Every finite set of times lies inside one such prefix.
Mathlib's `IsProjectiveLimit.unique` then identifies the two measures.
Individual coordinate laws alone need not determine the joint law.
-/

@[expose] public section

open Preorder

namespace MeasureTheory.ProbabilityMeasure

variable {S : Type*} [MeasurableSpace S]

section

variable {μ ν : Measure (ℕ → S)}
  (hprefix : ∀ n, μ.map (frestrictLe n) = ν.map (frestrictLe n))

include hprefix in
private lemma map_restrict_eq (I : Finset ℕ) : μ.map I.restrict = ν.map I.restrict := by
  rw [← Finset.restrict₂_comp_restrict I.subset_Iic_sup_id,
    ← Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _),
    ← Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _)]
  exact congrArg (Measure.map _) (hprefix (I.sup id))

end

/-- Two laws of sequences coincide exactly when their joint laws through
every finite time agree. The state space can be uncountable. -/
theorem ext_iff_map_frestrictLe (μ ν : ProbabilityMeasure (ℕ → S)) :
    μ = ν ↔ ∀ n, (μ : Measure (ℕ → S)).map (frestrictLe n) =
      (ν : Measure (ℕ → S)).map (frestrictLe n) := by
  refine ⟨fun h _ => h ▸ rfl, fun h => toMeasure_injective ?_⟩
  have hμ : IsProjectiveLimit (μ : Measure (ℕ → S))
      (fun I => (μ : Measure (ℕ → S)).map I.restrict) := fun _ => rfl
  exact hμ.unique (fun I => (map_restrict_eq h I).symm)

end MeasureTheory.ProbabilityMeasure
