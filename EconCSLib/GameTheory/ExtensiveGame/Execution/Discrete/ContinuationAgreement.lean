/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationTruncation
public import EconCSLib.Math.Probability.FiniteLaw.Bounds

/-!
# Comparing stopped payoffs across continuation horizons

A terminal event retains its incoming action for one step. Subsequent steps
repeat the terminal state with an empty action marker. A horizon-dependent
payoff must agree across that extension for the unfinished-mass radius to
control changes of the stopped center.

`EventHistoryPolicy.abs_stoppedCenterFrom_sub_le` and its state-prefix analogue
compare any two ordered finite horizons. They require a terminal bound and
one-step agreement, and make no assumptions about eventual termination or
the existence of an infinite-path payoff.
-/

public section

namespace KernelArena

variable {A : KernelArena} {start : ℕ}

/-- A path-dependent payoff may inspect any part of the recorded prefix.
Once the path stops, padding by an empty action must preserve its value. -/
structure EventContinuationPayoff.TerminalAgreement
    (payoff : A.EventContinuationPayoff start) (bound : ℚ≥0) : Prop where
  /-- Only terminal payoffs enter a stopped expectation. -/
  bounded : ∀ k (h : A.EventPrefix (start + k)),
    IsEmpty (A.Action h.latestState) → |payoff k h| ≤ (bound : ℚ)
  /-- Terminal padding preserves the payoff at the next horizon. -/
  stable : ∀ k (h : A.EventPrefix (start + k)),
    IsEmpty (A.Action h.latestState) →
      payoff (k + 1) (h.snoc (PathEvent.initial h.latestState)) = payoff k h

/-- A bounded terminal payoff on state prefixes, stable under terminal repetition. -/
structure StateContinuationPayoff.TerminalAgreement
    (payoff : A.StateContinuationPayoff start) (bound : ℚ≥0) : Prop where
  /-- Only terminal payoffs enter a stopped expectation. -/
  bounded : ∀ k (h : A.StatePrefix (start + k)),
    IsEmpty (A.Action h.latest) → |payoff k h| ≤ (bound : ℚ)
  /-- Terminal repetition preserves the payoff at the next horizon. -/
  stable : ∀ k (h : A.StatePrefix (start + k)),
    IsEmpty (A.Action h.latest) → payoff (k + 1) (h.snoc h.latest) = payoff k h

variable [(s : A.State) → Decidable (IsEmpty (A.Action s))]
variable {bound : ℚ≥0} {first later : ℕ}

namespace EventHistoryPolicy

variable (policy : A.EventHistoryPolicy) (initial : A.EventPrefix start)
variable {payoff : A.EventContinuationPayoff start}

-- Pull the later value back one transition at a time. Each pullback stays
-- bounded and agrees with the earlier payoff on every terminal prefix.
private theorem abs_expected_sub_center
    (cert : payoff.TerminalAgreement bound) (hle : first ≤ later)
    (value : A.EventPrefix (start + later) → ℚ)
    (bounded : ∀ h, |value h| ≤ (bound : ℚ))
    (agree : ∀ h, IsEmpty (A.Action h.latestState) → value h = payoff later h) :
    |(policy.prefixLawFrom start initial later).expectRat value -
      policy.stoppedCenterFrom start initial payoff first| ≤
      (policy.truncationRadiusFrom start initial bound first : ℚ) := by
  induction later, hle using Nat.le_induction with
  | base =>
    rw [truncationRadiusFrom, NNRat.cast_mul]
    unfold stoppedCenterFrom stoppedExpectedValueFrom expectedPrefixValueFrom unfinishedMassFrom
    apply FiniteLaw.abs_expectRat_sub_le
    intro h
    by_cases ht : IsEmpty (A.Action h.latestState)
    · simp [ht, agree h ht]
    · simpa [ht] using bounded h
  | succ k _ ih =>
    rw [prefixLawFrom_succ, FiniteLaw.expectRat_bind]
    refine ih _ ?_ ?_
    · intro h
      exact FiniteLaw.abs_expectRat_le _ value bound bounded
    · intro h ht
      rw [stoppedStepLaw_of_terminal _ _ _ ht, FiniteLaw.expectRat_map, FiniteLaw.expectRat_pure]
      exact (agree _ (by simpa using ht)).trans (cert.stable k h ht)

/-- The unfinished-mass radius at the earlier horizon bounds the difference
to every later stopped center, even when the payoff uses recorded actions. -/
theorem abs_stoppedCenterFrom_sub_le
    (cert : payoff.TerminalAgreement bound) (hle : first ≤ later) :
    |policy.stoppedCenterFrom start initial payoff later -
      policy.stoppedCenterFrom start initial payoff first| ≤
      (policy.truncationRadiusFrom start initial bound first : ℚ) := by
  apply abs_expected_sub_center policy initial cert hle
    (fun h => if IsEmpty (A.Action h.latestState) then payoff later h else 0)
  · intro h
    split
    · exact cert.bounded _ _ ‹_›
    · simp
  · intro h ht
    exact ite_eq_left ht

/-- For a certified payoff, the radius returned by a successful search
bounds the error against every later stopped center. -/
theorem abs_stoppedCenterFrom_sub_le_of_search
    (cert : payoff.TerminalAgreement bound) {tolerance radius : ℚ≥0}
    {budget : ℕ} {center : ℚ}
    (hsearch : policy.searchTruncationFrom start initial payoff bound tolerance budget =
      some (first, center, radius)) (hle : first ≤ later) :
    |policy.stoppedCenterFrom start initial payoff later - center| ≤ (radius : ℚ) := by
  have heq := (policy.searchTruncationFrom_sound start initial payoff bound tolerance budget
    first center radius hsearch).2.1
  unfold truncationEstimateFrom at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact policy.abs_stoppedCenterFrom_sub_le initial cert hle

end EventHistoryPolicy

namespace StateHistoryPolicy

variable (policy : A.StateHistoryPolicy) (initial : A.StatePrefix start)
variable {payoff : A.StateContinuationPayoff start}

/-- State-prefix payoffs inherit the cross-horizon bound by forgetting
the recorded actions of the event executor. -/
theorem abs_stoppedCenterFrom_sub_le
    (cert : payoff.TerminalAgreement bound) (hle : first ≤ later) :
    |policy.stoppedCenterFrom start initial payoff later -
      policy.stoppedCenterFrom start initial payoff first| ≤
      (policy.truncationRadiusFrom start initial bound first : ℚ) := by
  let events : A.EventPrefix start := fun i => PathEvent.initial (initial i)
  let reward : A.EventContinuationPayoff start := fun k h => payoff k h.states
  have hreward : reward.TerminalAgreement bound := by
    constructor
    · exact fun k h ht => cert.bounded k h.states ht
    · intro k h ht
      simpa only [reward, EventPrefix.states_snoc, PathEvent.state_initial,
        EventPrefix.latest_states] using cert.stable k h.states ht
  have h := policy.toEventHistoryPolicy.abs_stoppedCenterFrom_sub_le events hreward hle
  simp only [reward, StateHistoryPolicy.toEventHistoryPolicy_stoppedCenterFrom_states,
    StateHistoryPolicy.toEventHistoryPolicy_truncationRadiusFrom_states] at h
  exact h

/-- For a certified payoff, the radius returned by a successful search
bounds the error against every later stopped center. -/
theorem abs_stoppedCenterFrom_sub_le_of_search
    (cert : payoff.TerminalAgreement bound) {tolerance radius : ℚ≥0}
    {budget : ℕ} {center : ℚ}
    (hsearch : policy.searchTruncationFrom start initial payoff bound tolerance budget =
      some (first, center, radius)) (hle : first ≤ later) :
    |policy.stoppedCenterFrom start initial payoff later - center| ≤ (radius : ℚ) := by
  have heq := (policy.searchTruncationFrom_sound start initial payoff bound tolerance budget
    first center radius hsearch).2.1
  unfold truncationEstimateFrom at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact policy.abs_stoppedCenterFrom_sub_le initial cert hle

end StateHistoryPolicy

end KernelArena
