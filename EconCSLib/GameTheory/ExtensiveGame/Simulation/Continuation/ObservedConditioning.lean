/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.Conditioning
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.Observed

/-!
# Continuation.ObservedConditioning — observed conditional compatibility

This module lifts the raw positive-prefix conditional compatibility theorem
to canonical observed-game histories.

A canonical prefix always begins with the empty complete history at time zero.
The conditioning law therefore always starts there too. For nonempty initial
states use the raw event-prefix API with an explicitly aligned clock.

The certified data supply

* the marginal mass of another complete history's canonical event prefix;
* the regular conditional shifted event-path law at that prefix;
* its state-path projection;
* bounded expected utility under that conditional state law.

When the canonical prefix has nonzero marginal mass, these laws and expected
utilities agree exactly with constructive absolute-prefix continuation.
The conditional data projections require an explicit nonzero-mass witness;
there is no conditional-law value at a null history. `Nonempty` theorems
establish analytic existence without installing runtime instances.

The four accessors below reduce to fields of supplied data. Protecting them
from a `noncomputable` dependency checks this direction of data flow. It gives
no algorithm for conditioning a measure, computing an integral or obtaining
an instance from its existence proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ExtensiveGame.ObservedGame

universe uN

variable {N : Type uN}
variable {G : ObservedGame N ℝ}

namespace MeasurableKernelPresentation.KernelBehavioralProfile

variable
  {model : MeasurableHistoryModel G}
  {presentation : G.MeasurableKernelPresentation model}

/-- Supplied masses and conditional laws at canonical histories.

Conditioning is partial: event and state laws can be projected only with a
certificate that the conditioning prefix has nonzero mass. Null prefixes
receive no default posterior. -/
class ConditionalContinuation (profile : presentation.KernelBehavioralProfile) where
  /-- Supplied marginal mass of each canonical prefix. -/
  prefixMass : CompleteHistory G → ℝ≥0∞
  /-- The supplied masses agree exactly with the execution prefix laws. -/
  prefixMass_eq : ∀ root,
    prefixMass root =
      profile.compiledPolicy.prefixMeasure model.toArena_terminalSet_measurable
        (Arena.HistoryFrom.nil G.base.toArena G.base.init)
        (MeasurableHistoryModel.canonicalContinuationStart root)
        {model.canonicalContinuationPrefix root}
  /-- Supplied conditional event law on the positive-mass domain. -/
  eventLaw : [StandardBorelSpace (ℕ → model.toArena.PathEvent)] →
    [Nonempty (ℕ → model.toArena.PathEvent)] →
    (root : CompleteHistory G) →
    prefixMass root ≠ 0 → Measure (ℕ → model.toArena.PathEvent)
  /-- Agreement with the regular conditional kernel on the admitted domain. -/
  eventLaw_eq : ∀ [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)] root hpositive,
    eventLaw root hpositive =
      profile.compiledPolicy.conditionalTailKernel model.toArena_terminalSet_measurable
        (Arena.HistoryFrom.nil G.base.toArena G.base.init)
        (MeasurableHistoryModel.canonicalContinuationStart root)
        (model.canonicalContinuationPrefix root)
  /-- Supplied conditional state law on the same positive-mass domain. -/
  stateLaw : [StandardBorelSpace (ℕ → model.toArena.PathEvent)] →
    [Nonempty (ℕ → model.toArena.PathEvent)] →
    (root : CompleteHistory G) →
    prefixMass root ≠ 0 → Measure (ℕ → model.toArena.State)
  /-- Exact state projection of the supplied conditional event law. -/
  stateLaw_eq : ∀ [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)] root hpositive,
    stateLaw root hpositive =
      (eventLaw root hpositive).map MeasurableKernelArena.eventPathStates

/-- Conditional laws exist as mathematical data; this proof does not install
an executable or default conditional-law instance. -/
theorem ConditionalContinuation.nonempty
    (profile : presentation.KernelBehavioralProfile) :
    Nonempty (ConditionalContinuation profile) := by
  let mass := fun root =>
    profile.compiledPolicy.prefixMeasure model.toArena_terminalSet_measurable
      (Arena.HistoryFrom.nil G.base.toArena G.base.init)
      (MeasurableHistoryModel.canonicalContinuationStart root)
      {model.canonicalContinuationPrefix root}
  refine ⟨{
    prefixMass := mass
    prefixMass_eq := fun _ => rfl
    eventLaw := by
      intro _ _ root _
      exact profile.compiledPolicy.conditionalTailKernel model.toArena_terminalSet_measurable
        (Arena.HistoryFrom.nil G.base.toArena G.base.init)
        (MeasurableHistoryModel.canonicalContinuationStart root)
        (model.canonicalContinuationPrefix root)
    eventLaw_eq := by intros; rfl
    stateLaw := by
      intro _ _ root _
      exact (profile.compiledPolicy.conditionalTailKernel model.toArena_terminalSet_measurable
        (Arena.HistoryFrom.nil G.base.toArena G.base.init)
        (MeasurableHistoryModel.canonicalContinuationStart root)
        (model.canonicalContinuationPrefix root)).map MeasurableKernelArena.eventPathStates
    stateLaw_eq := by intros; rfl }⟩

/-- Supplied marginal probability of the canonical prefix of `root`. -/
def canonicalContinuationPrefixMass
    (profile : presentation.KernelBehavioralProfile)
    [laws : ConditionalContinuation profile]
    (root : CompleteHistory G) : ℝ≥0∞ :=
  laws.prefixMass root

/-- Self-conditioning at the empty initial history always has unit mass. -/
@[simp]
theorem canonicalContinuationPrefixMass_init
    (profile : presentation.KernelBehavioralProfile)
    [laws : ConditionalContinuation profile] :
    profile.canonicalContinuationPrefixMass
      (Arena.HistoryFrom.nil G.base.toArena G.base.init) = 1 := by
  rw [canonicalContinuationPrefixMass, laws.prefixMass_eq]
  erw [profile.compiledPolicy.prefixMeasure_eq_partialTraj, Kernel.partialTraj_self,
    Kernel.id_apply]
  exact Measure.dirac_apply_of_mem (Set.mem_singleton _)

/-- Supplied conditional event law, defined only at a positive-mass prefix. -/
def conditionalContinuationEventPathMeasure
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    [laws : ConditionalContinuation profile]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    Measure (ℕ → model.toArena.PathEvent) :=
  laws.eventLaw root hpositive

/-- Positive-prefix conditioning equals absolute-prefix continuation. -/
theorem conditionalContinuationEventPathMeasure_eq_continuation
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    [laws : ConditionalContinuation profile]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    profile.conditionalContinuationEventPathMeasure root hpositive =
      profile.continuationEventPathMeasure root := by
  change laws.eventLaw root hpositive = _
  erw [laws.eventLaw_eq]
  apply profile.compiledPolicy.conditionalTailKernel_apply_eq_tailEventPathMeasureFromPrefix
    model.toArena_terminalSet_measurable (Arena.HistoryFrom.nil G.base.toArena G.base.init)
    (MeasurableHistoryModel.canonicalContinuationStart root)
    (model.canonicalContinuationPrefix root)
  have hmass := laws.prefixMass_eq root
  exact hmass ▸ hpositive

/-- Supplied conditional state law on the positive-mass domain. -/
def conditionalContinuationStatePathMeasure
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    [laws : ConditionalContinuation profile]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    Measure (ℕ → model.toArena.State) :=
  laws.stateLaw root hpositive

/-- Conditional state laws retain the exact continuation state projection. -/
theorem conditionalContinuationStatePathMeasure_eq_continuation
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    [laws : ConditionalContinuation profile]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    profile.conditionalContinuationStatePathMeasure root hpositive =
      profile.continuationStatePathMeasure root := by
  change laws.stateLaw root hpositive = _
  erw [laws.stateLaw_eq]
  change (profile.conditionalContinuationEventPathMeasure
    root hpositive).map MeasurableKernelArena.eventPathStates = _
  rw [profile.conditionalContinuationEventPathMeasure_eq_continuation
    root hpositive]
  rfl

/-- Conditioning on the singleton initial prefix recovers the entire state law. -/
theorem conditionalContinuationStatePathMeasure_init
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    [ConditionalContinuation profile] :
    profile.conditionalContinuationStatePathMeasure
      (Arena.HistoryFrom.nil G.base.toArena G.base.init) (by simp) =
      profile.statePathMeasure (Arena.HistoryFrom.nil G.base.toArena G.base.init) := by
  rw [profile.conditionalContinuationStatePathMeasure_eq_continuation,
    profile.continuationStatePathMeasure_init]

end MeasurableKernelPresentation.KernelBehavioralProfile

namespace MeasurableHistoryModel.BoundedPathUtility

open MeasurableKernelPresentation.KernelBehavioralProfile

variable
  {model : MeasurableHistoryModel G}
  (evaluation : MeasurableHistoryModel.BoundedPathUtility model)

/-- Supplied exact conditional expectations; integration is a certificate,
not a data-producing algorithm. -/
class ConditionalEvaluation
    {presentation : G.MeasurableKernelPresentation model}
    (profile : presentation.KernelBehavioralProfile)
    [ConditionalContinuation profile] where
  /-- Expected utility for each player at an admitted conditional root. -/
  value : [StandardBorelSpace (ℕ → model.toArena.PathEvent)] →
    [Nonempty (ℕ → model.toArena.PathEvent)] →
    (root : CompleteHistory G) →
    profile.canonicalContinuationPrefixMass root ≠ 0 → N → ℝ
  /-- The supplied utility is exactly the integral under the supplied state law. -/
  value_eq : ∀ [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)] root hpositive i,
    value root hpositive i =
      ∫ path, evaluation.utility i path
        ∂profile.conditionalContinuationStatePathMeasure root hpositive

/-- Conditional integrals exist without a runtime selection of their values. -/
theorem ConditionalEvaluation.nonempty
    {presentation : G.MeasurableKernelPresentation model}
    (profile : presentation.KernelBehavioralProfile)
    [ConditionalContinuation profile] :
    Nonempty (ConditionalEvaluation evaluation profile) := by
  exact ⟨{
    value := by
      intro _ _ root hpositive i
      exact ∫ path, evaluation.utility i path
        ∂profile.conditionalContinuationStatePathMeasure root hpositive
    value_eq := by intros; rfl }⟩

/-- Supplied expected utility on the shifted tail after conditioning.
Use `originalObjectiveAt root` for an objective on the original path. -/
def conditionalContinuationExpectedUtility
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    {presentation : G.MeasurableKernelPresentation model}
    (profile : presentation.KernelBehavioralProfile)
    [ConditionalContinuation profile]
    [values : ConditionalEvaluation evaluation profile]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0)
    (i : N) : ℝ :=
  values.value root hpositive i

/-- Positive-prefix conditional expected utility equals continuation utility. -/
theorem conditionalContinuationExpectedUtility_eq_continuation
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    {presentation : G.MeasurableKernelPresentation model}
    (profile : presentation.KernelBehavioralProfile)
    [ConditionalContinuation profile]
    [values : ConditionalEvaluation evaluation profile]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0)
    (i : N) :
    evaluation.conditionalContinuationExpectedUtility
        profile root hpositive i =
      evaluation.continuationExpectedUtility profile root i := by
  change values.value root hpositive i = _
  rw [values.value_eq]
  unfold continuationExpectedUtility
  rw [profile.conditionalContinuationStatePathMeasure_eq_continuation
    root hpositive]

end MeasurableHistoryModel.BoundedPathUtility

end ExtensiveGame.ObservedGame
