/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.Math.Probability.Effective.Analytic
meta import EconCSLib.Math.Probability.Effective

/-!
# Thresholding a uniform draw

Send a point of the unit interval to true precisely in its first quarter.
Check the signed observable numerically, then certify both Boolean events
against a deterministic Markov kernel. The law and kernel composition tests
use this same certificate.
-/

open EffectiveProbability EffectiveProbability.UniformUnitInterval
open MeasureTheory ProbabilityTheory

private abbrev Point := Set.Icc (0 : ℝ) 1

private def low : EventCode := [(0, 1/4)]

private def threshold : EffectiveKernel EventCode Bool where
  pullEvent b :=
    if b then .indicator low else .add (.const 1) (.scale (-1) (.indicator low))

#guard expectRat (threshold.pullObservable
  (.add (.indicator true) (.scale (-1) (.indicator false)))) = -1/2

private def bits : EventSemantics Bool Bool where
  denote b := {b}
  measurable_denote _ := measurableSet_singleton _

-- Use the very same preimage for a one-event map and for the two-event kernel.
example : ∃ f : Point → Bool, ∃ hf : Measurable f,
    let κ := Kernel.deterministic f hf
    (law.bind threshold).Represents bits (κ ∘ₘ (volume : Measure Point)) ∧
    ((kernel EventCode).comp threshold).Represents eventSemantics bits
      (κ ∘ₖ Kernel.const Point (volume : Measure Point)) ∧
    (law.map (⟨fun _ : Unit => low⟩ : EffectiveMap EventCode Unit)).Represents
      (⟨fun _ => {true}, fun _ => measurableSet_singleton _⟩ : EventSemantics Unit Bool)
      ((volume : Measure Point).map f) := by
  classical
  let f : Point → Bool := fun x => if x ∈ eventSemantics.denote low then true else false
  have hf : Measurable f := Measurable.ite (eventSemantics.measurable_denote low)
    measurable_const measurable_const
  have h : threshold.Represents eventSemantics bits (Kernel.deterministic f hf) := by
    refine ⟨inferInstance, ?_⟩
    intro b
    have hlow := SimpleObservable.Denotes.indicator (semantics := eventSemantics) low
    cases b
    · refine (SimpleObservable.Denotes.add (.const 1) (.scale (-1) hlow)).congr ?_
      funext x
      by_cases hx : x ∈ eventSemantics.denote low <;>
        simp [Kernel.deterministic_apply, Measure.real, bits, f, hx]
    · refine hlow.congr ?_
      funext x
      by_cases hx : x ∈ eventSemantics.denote low <;>
        simp [Kernel.deterministic_apply, Measure.real, bits, f, hx]
  refine ⟨f, hf, EffectiveKernel.Represents.bind law_represents_volume h,
    (kernel_represents_volume eventSemantics).comp h, ?_⟩
  apply law_represents_volume.map
  refine ⟨hf, ?_⟩
  intro event
  ext x
  simp [f]
