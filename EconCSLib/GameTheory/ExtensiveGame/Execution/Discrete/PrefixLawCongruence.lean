/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectiveKernelBehavioralProfile

/-!
# Congruence of finite event-prefix execution

`EventHistoryPolicy.prefixLawFrom_congr_equivalent` lifts equivalent
action laws at live prefixes to equivalent laws on entire event prefixes
at every finite horizon. In particular, a compiled behavioral profile can
use the presentation's fixed law directly at chance prefixes. This preserves
event distributions even when the compiled actions split or reorder atoms.
-/

@[expose] public section

namespace KernelArena

variable {A : KernelArena}

namespace EventHistoryPolicy

variable [(state : A.State) → Decidable (IsEmpty (A.Action state))]

/-- Equivalent actions induce equivalent stopped events. Terminal prefixes
require no action laws. -/
theorem stoppedStepLaw_congr_equivalent (left right : A.EventHistoryPolicy)
    (time : ℕ) (history : A.EventPrefix time)
    (h : ∀ live, (left time history live).Equivalent (right time history live)) :
    (left.stoppedStepLaw time history).Equivalent (right.stoppedStepLaw time history) := by
  by_cases ht : IsEmpty (A.Action history.latestState)
  · rw [stoppedStepLaw_of_terminal _ _ _ ht, stoppedStepLaw_of_terminal _ _ _ ht]
    exact .refl _
  · rw [stoppedStepLaw_of_nonterminal _ _ _ ht, stoppedStepLaw_of_nonterminal _ _ _ ht]
    unfold stepLaw
    exact (h ht).bind fun _ => .refl _

/-- Pointwise equivalence of the action laws on all live prefixes preserves
the joint distribution of the entire action-recording prefix. -/
theorem prefixLawFrom_congr_equivalent (left right : A.EventHistoryPolicy)
    (h : ∀ time history live, (left time history live).Equivalent (right time history live))
    (start : ℕ) (initialPrefix : A.EventPrefix start) (steps : ℕ) :
    (left.prefixLawFrom start initialPrefix steps).Equivalent
      (right.prefixLawFrom start initialPrefix steps) := by
  induction steps with
  | zero => exact .refl _
  | succ steps ih =>
      rw [prefixLawFrom_succ, prefixLawFrom_succ]
      apply ih.bind
      intro history
      exact (stoppedStepLaw_congr_equivalent left right _ history (h _ history)).map history.snoc

end EventHistoryPolicy

namespace EffectiveKernelBehavioralProfile

variable {presentation : A.EffectiveKernelPresentation}
variable (profile : EffectiveKernelBehavioralProfile presentation)

/-- Execute the fixed concrete chance law directly at chance prefixes and
the compiled behavioral policy at all other live prefixes. -/
def policyWithFixedChance : A.EventHistoryPolicy :=
  fun time history live =>
    if presentation.isChance time history then presentation.chanceLaw time history live
    else profile.compiledPolicy time history live

/-- Substituting the fixed chance law preserves the compiled action law at
each live prefix. -/
theorem compiledPolicy_equivalent_policyWithFixedChance
    (time : ℕ) (history : A.EventPrefix time)
    (live : ¬ IsEmpty (A.Action history.latestState)) :
    (profile.compiledPolicy time history live).Equivalent
      (profile.policyWithFixedChance time history live) := by
  unfold policyWithFixedChance
  split
  · exact profile.compiledPolicy_of_chance time history live ‹_›
  · exact .refl _

/-- The profile's bounded execution has the same event-prefix distribution
as execution with the presentation's fixed chance laws, at any start time. -/
theorem finitePrefixLawFrom_equivalent_fixedChance
    (start : ℕ) (initialPrefix : A.EventPrefix start) (steps : ℕ) :
    (profile.finitePrefixLawFrom start initialPrefix steps).Equivalent
      (@EventHistoryPolicy.prefixLawFrom A presentation.terminalDecision
        profile.policyWithFixedChance start initialPrefix steps) :=
  @EventHistoryPolicy.prefixLawFrom_congr_equivalent A presentation.terminalDecision
    profile.compiledPolicy profile.policyWithFixedChance
    profile.compiledPolicy_equivalent_policyWithFixedChance start initialPrefix steps

end EffectiveKernelBehavioralProfile

end KernelArena
