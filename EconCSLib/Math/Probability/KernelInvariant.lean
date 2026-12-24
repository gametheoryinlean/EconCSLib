/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Kernel composition under an invariant measure

`Measure.comp_eq_of_map_eq_self_of_forall` compares two kernels after a measurable
transformation preserving the input measure. No measurability of the set on
which the kernels coincide is needed.
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- If a measure is invariant under a measurable reset and two kernels agree
after that reset at every input, then their compositions with the invariant
measure agree. This lemma avoids converting a possibly nonmeasurable
fixed-point condition into an almost-everywhere proposition. -/
theorem comp_eq_of_map_eq_self_of_forall
    {X Y : Type*}
    [MeasurableSpace X]
    [MeasurableSpace Y]
    (μ : Measure X)
    (κ η : Kernel X Y)
    (reset : X → X)
    (hreset : Measurable reset)
    (hinvariant : μ.map reset = μ)
    (hkernel :
      ∀ x, κ (reset x) = η (reset x)) :
    κ ∘ₘ μ = η ∘ₘ μ := by
  have h : κ.comap reset hreset = η.comap reset hreset :=
    Kernel.ext fun x => by
      rw [Kernel.comap_apply, Kernel.comap_apply, hkernel]
  calc
    κ ∘ₘ μ = κ ∘ₘ (μ.map reset) := by rw [hinvariant]
    _ = η ∘ₘ (μ.map reset) := by
      rw [← deterministic_comp_eq_map hreset, comp_assoc, comp_assoc,
        Kernel.comp_deterministic_eq_comap, Kernel.comp_deterministic_eq_comap, h]
    _ = η ∘ₘ μ := by rw [hinvariant]

end MeasureTheory.Measure
