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

The canonical prefix mass comes from the compiled policy's event trajectory.
A nonzero-mass witness is required to evaluate the conditional event law,
its state projection, and bounded expected utility. These analytic definitions
agree with absolute-prefix continuation on that domain. At null histories
use the continuation API directly.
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

/-- Marginal probability of the canonical event prefix leading to `root`. -/
noncomputable def canonicalContinuationPrefixMass
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G) : ℝ≥0∞ :=
  profile.compiledPolicy.prefixMeasure model.toArena_terminalSet_measurable
    (Arena.HistoryFrom.nil G.base.toArena G.base.init)
    (MeasurableHistoryModel.canonicalContinuationStart root)
    {model.canonicalContinuationPrefix root}

/-- Self-conditioning at the empty initial history always has unit mass. -/
@[simp]
theorem canonicalContinuationPrefixMass_init
    (profile : presentation.KernelBehavioralProfile) :
    profile.canonicalContinuationPrefixMass
      (Arena.HistoryFrom.nil G.base.toArena G.base.init) = 1 := by
  let initial : model.toArena.State := Arena.HistoryFrom.nil G.base.toArena G.base.init
  change profile.compiledPolicy.prefixMeasure model.toArena_terminalSet_measurable
    initial 0 {fun _ : Finset.Iic 0 => model.toArena.initialEvent initial} = 1
  rw [profile.compiledPolicy.prefixMeasure_eq_partialTraj, Kernel.partialTraj_self,
    Kernel.id_apply]
  exact Measure.dirac_apply_of_mem (Set.mem_singleton _)

/-- Regular conditional event law, defined only at a positive-mass prefix. -/
noncomputable def conditionalContinuationEventPathMeasure
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G)
    (_hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    Measure (ℕ → model.toArena.PathEvent) :=
  profile.compiledPolicy.conditionalTailKernel model.toArena_terminalSet_measurable
    (Arena.HistoryFrom.nil G.base.toArena G.base.init)
    (MeasurableHistoryModel.canonicalContinuationStart root)
    (model.canonicalContinuationPrefix root)

/-- Positive-prefix conditioning equals absolute-prefix continuation. -/
theorem conditionalContinuationEventPathMeasure_eq_continuation
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    profile.conditionalContinuationEventPathMeasure root hpositive =
      profile.continuationEventPathMeasure root := by
  exact profile.compiledPolicy.conditionalTailKernel_apply_eq_tailEventPathMeasureFromPrefix
    model.toArena_terminalSet_measurable (Arena.HistoryFrom.nil G.base.toArena G.base.init)
    (MeasurableHistoryModel.canonicalContinuationStart root)
    (model.canonicalContinuationPrefix root) hpositive

/-- Conditional state law on the positive-mass domain. -/
noncomputable def conditionalContinuationStatePathMeasure
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    Measure (ℕ → model.toArena.State) :=
  (profile.conditionalContinuationEventPathMeasure root hpositive).map
    MeasurableKernelArena.eventPathStates

/-- Conditional state laws retain the exact continuation state projection. -/
theorem conditionalContinuationStatePathMeasure_eq_continuation
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    profile.conditionalContinuationStatePathMeasure root hpositive =
      profile.continuationStatePathMeasure root := by
  rw [conditionalContinuationStatePathMeasure,
    profile.conditionalContinuationEventPathMeasure_eq_continuation,
    profile.continuationStatePathMeasure_eq_map_eventPathMeasure]

/-- Conditioning on the singleton initial prefix recovers the entire state law. -/
theorem conditionalContinuationStatePathMeasure_init
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (profile : presentation.KernelBehavioralProfile) :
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

/-- Expected utility on the shifted tail after conditioning.
Use `originalObjectiveAt root` for an objective on the original path. -/
noncomputable def conditionalContinuationExpectedUtility
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    {presentation : G.MeasurableKernelPresentation model}
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0)
    (i : N) : ℝ :=
  ∫ path, evaluation.utility i path
    ∂profile.conditionalContinuationStatePathMeasure root hpositive

/-- Positive-prefix conditional expected utility equals continuation utility. -/
theorem conditionalContinuationExpectedUtility_eq_continuation
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    {presentation : G.MeasurableKernelPresentation model}
    (profile : presentation.KernelBehavioralProfile)
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0)
    (i : N) :
    evaluation.conditionalContinuationExpectedUtility
        profile root hpositive i =
      evaluation.continuationExpectedUtility profile root i := by
  unfold conditionalContinuationExpectedUtility continuationExpectedUtility
  rw [profile.conditionalContinuationStatePathMeasure_eq_continuation
    root hpositive]

end MeasurableHistoryModel.BoundedPathUtility

end ExtensiveGame.ObservedGame
