/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Core
public import EconCSLib.GameTheory.ExtensiveGame.Observed.DeferredSampling.Execution

/-!
# EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Execution

At one selected root, `finiteLawMixedToBehavioral_boundedHistoryLaw` identifies
the bounded complete-history law of a finite mixture of plans with that of
the behavioral profile obtained by conditioning. At a player step, condition
only the acting player's plan on the observed action. At a chance step the
product law stays fixed. The payoff result follows by mapping histories.
For finite decision presentations, pruning impossible plan branches
preserves the bounded payoff law at every history.
-/

@[expose] public section

namespace ExtensiveGame.ObservedChanceGame

variable {N U : Type*} (G : ObservedChanceGame N U)

-- Expose one player's next action before sampling the remaining plan. Only
-- observations with a positive marginal require a matching continuation.
private theorem bind_independent_observation
    {ι : Type*} [Fintype ι] [LinearOrder ι] {X : ι → Type*}
    {A B : Type*} [DecidableEq A]
    (laws : (i : ι) → FiniteLaw (X i)) (i : ι) (observe : X i → A)
    (next : A → ((j : ι) → X j) → FiniteLaw B) (target : A → FiniteLaw B)
    (step : ∀ a posterior, (laws i).conditionOnFiber observe a = some posterior →
      ((FiniteLaw.fintypePi (Function.update laws i posterior)).bind (next a)).Equivalent
        (target a)) :
    ((FiniteLaw.fintypePi laws).bind fun x => next (observe (x i)) x).Equivalent
      (((laws i).map observe).bind target) := by
  let joint := FiniteLaw.fintypePi laws
  let action := fun x : (j : ι) → X j => observe (x i)
  have marginal : (joint.map action).Equivalent ((laws i).map observe) := by
    simpa only [FiniteLaw.map_comp, Function.comp_def, joint, action] using
      (FiniteLaw.fintypePi_map_apply laws i).map observe
  refine (FiniteLaw.bind_conditionOnFiber joint action (fun _ => joint) next).symm.trans ?_
  refine (marginal.bind (fun _ => FiniteLaw.Equivalent.refl _)).trans ?_
  apply FiniteLaw.bind_congr_positive
  intro a ha
  have possible := ((laws i).fiberPossible_iff_hasPositiveAtom observe a).mpr ha
  obtain ⟨posterior, hp⟩ : ∃ p, (laws i).conditionOnFiber observe a = some p := by
    rw [← Option.ne_none_iff_exists', Ne, FiniteLaw.conditionOnFiber_eq_none_iff]
    exact possible
  have product := FiniteLaw.fintypePi_conditionOnFiber laws i observe a
  rw [hp, Option.map_some] at product
  have conditioned :
      (((joint.conditionOnFiber action a).getD joint)).Equivalent
        (FiniteLaw.fintypePi (Function.update laws i posterior)) := by
    have get {l : Option (FiniteLaw ((j : ι) → X j))} {r}
        (h : Option.Rel FiniteLaw.Equivalent l (some r)) :
        (l.getD joint).Equivalent r := by
      cases h with
      | some he => exact he
    exact get product
  exact (conditioned.bind (fun _ => FiniteLaw.Equivalent.refl _)).trans (step a posterior hp)

section Posterior

variable
    [Fintype N] [LinearOrder N]
    [∀ (i : N) (information : G.observed.RepresentedInfo i),
      DecidableEq
        (G.observed.InfoAction i information.1)]
    [(state : G.observed.base.State) →
      Decidable
        (G.observed.base.isTerminal state)]
    (certificate : G.observed.RecallCertificate)
    (profile : G.observed.MixedProfile)
    (offPath : G.observed.BehavioralProfile)
    (root :
      G.observed.base.toArena.HistoryFrom
        G.observed.base.init)

-- The invariant ranges over every continuation with successful posteriors.
private def RealizesAfter (fuel : ℕ) : Prop :=
  ∀ {finish : G.observed.base.State}
    (suffix : G.observed.base.toArena.History root.1 finish)
    (posteriorProfile : G.observed.MixedProfile),
    (∀ i, profile.posteriorAfterDecisions G.observed
      (G.observed.relativeOwnDecisionHistories root ⟨finish, root.2.append suffix⟩) i =
      some (posteriorProfile i)) →
    let current :
        G.observed.base.toArena.HistoryFrom
          G.observed.base.init :=
      ⟨finish, root.2.append suffix⟩
    ((posteriorProfile.pureProfileLaw G.observed).bind
      (fun pureProfile =>
        G.observed.base.toArena.stochasticHistoryLawFrom
          (BehavioralProfile.toHistoryPolicy G
            (pureProfile.toBehavioral G.observed))
          current fuel)).Equivalent
      (G.observed.base.toArena.stochasticHistoryLawFrom
          (BehavioralProfile.toHistoryPolicy G
            (certificate.behavioralizeMixedProfileFrom
              G.observed root profile offPath))
        current fuel)

-- Recall identifies the player's current action law. Conditioning updates
-- only that player, so the induction hypothesis applies after each action.
private theorem realizesAfter_player
    {fuel : ℕ}
    (ih : G.RealizesAfter certificate profile offPath root fuel)
    {finish : G.observed.base.State}
    (suffix :
      G.observed.base.toArena.History
        root.1 finish)
    (posteriorProfile : G.observed.MixedProfile)
    (hposterior :
      ∀ i,
        profile.posteriorAfterDecisions
            G.observed
            (G.observed.relativeOwnDecisionHistories
              root
              ⟨finish, root.2.append suffix⟩) i =
          some (posteriorProfile i))
    (i : N) (hmover : G.observed.base.mover finish = some i)
    (hterminal : ¬ G.observed.base.isTerminal finish) :
    let current :
        G.observed.base.toArena.HistoryFrom
          G.observed.base.init :=
      ⟨finish, root.2.append suffix⟩
    ((posteriorProfile.pureProfileLaw G.observed).bind
      (fun pureProfile =>
        G.observed.base.toArena.stochasticHistoryLawFrom
          (BehavioralProfile.toHistoryPolicy G
            (pureProfile.toBehavioral G.observed))
          current (fuel + 1))).Equivalent
      (G.observed.base.toArena.stochasticHistoryLawFrom
          (BehavioralProfile.toHistoryPolicy G
            (certificate.behavioralizeMixedProfileFrom
              G.observed root profile offPath))
        current (fuel + 1)) := by
  let current :
      G.observed.base.toArena.HistoryFrom
        G.observed.base.init :=
    ⟨finish, root.2.append suffix⟩
  let behavioralProfile :
      G.observed.BehavioralProfile :=
    certificate.behavioralizeMixedProfileFrom
      G.observed root profile offPath
  change
    ((posteriorProfile.pureProfileLaw
      G.observed).bind
        (fun pureProfile =>
          G.observed.base.toArena.stochasticHistoryLawFrom
            (BehavioralProfile.toHistoryPolicy G
              (pureProfile.toBehavioral
                G.observed))
            current (fuel + 1))).Equivalent
      (G.observed.base.toArena.stochasticHistoryLawFrom
        (BehavioralProfile.toHistoryPolicy G
          behavioralProfile)
        current (fuel + 1))
  have hmover' := hmover
  have hnonterminal' := hterminal
  change G.observed.base.mover current.1 = some i at hmover
  change ¬ G.observed.base.isTerminal current.1 at hterminal
  rw [G.observed.base.toArena.stochasticHistoryLawFrom_succ_of_not_terminal
    (BehavioralProfile.toHistoryPolicy G behavioralProfile) current fuel hterminal]
  simp_rw [Arena.stochasticHistoryLawFrom, dite_eq_right hterminal]
  let hdecision :=
    G.observed.base.toArena.isDecision_of_not_isTerminal
      current.1 hterminal
  let hdecision' :=
    G.observed.base.toArena.isDecision_of_not_isTerminal
      finish hnonterminal'
  let information :=
    G.observed.representedInfoAt
      current i hmover hdecision
  let abstractToConcrete :=
    G.observed.actionEquiv
      current i hmover hdecision
  let currentPlanLaw :
      FiniteLaw
        (G.observed.PureStrategy i) :=
    posteriorProfile i
  have hposteriorAtCurrent :
      (profile i).posteriorAfterDecisions
          G.observed
          (G.observed.relativeOwnDecisionHistories
            root
            ⟨finish, root.2.append suffix⟩ i) =
        some currentPlanLaw := by
    simpa [ObservedGame.MixedProfile.posteriorAfterDecisions,
      currentPlanLaw, current] using hposterior i
  have hpureStep
      (pureProfile :
        G.observed.PureProfile) :
      BehavioralProfile.toHistoryPolicy
          G
          (pureProfile.toBehavioral
            G.observed)
          current hterminal =
        FiniteLaw.pure
          (abstractToConcrete
            (pureProfile i
              information)) := by
    simpa [abstractToConcrete,
      information] using!
      G.pureProfile_toBehavioral_toHistoryPolicy_of_mover
        pureProfile current hterminal
        i hmover
  simp_rw [hpureStep, FiniteLaw.pure_bind]
  have htargetAction :
      BehavioralProfile.toHistoryPolicy
          G behavioralProfile
          current hterminal =
        (currentPlanLaw.map
          (fun pureStrategy =>
            pureStrategy information)).map
              abstractToConcrete := by
    rw [BehavioralProfile.toHistoryPolicy_of_mover
      G behavioralProfile current
      hterminal i hmover]
    unfold
      ObservedGame.BehavioralProfile.actionLawAt
      ObservedGame.BehavioralStrategy.actionLawAt
      ControlledObservedGame.BehavioralStrategy.actionLawAt
    dsimp only
    change
      (certificate.behavioralizeMixedFrom
          G.observed root i (profile i)
          (offPath i)
          information).map
            abstractToConcrete =
        _
    rw [certificate.behavioralizeMixedFrom_at_append
      G.observed root suffix i hmover' hdecision'
      (profile i) (offPath i)]
    change
      (((profile i).posteriorAfterDecisions
          G.observed
          (G.observed.relativeOwnDecisionHistories
            root current i)).map
        (fun conditioned =>
          conditioned.map fun pureStrategy =>
            pureStrategy information) |>.getD
          (offPath i information)).map abstractToConcrete = _
    rw [show
      (profile i).posteriorAfterDecisions
          G.observed
          (G.observed.relativeOwnDecisionHistories
            root current i) = some currentPlanLaw by
        simpa [current] using hposteriorAtCurrent]
    rfl
  rw [htargetAction, FiniteLaw.bind_map]
  let continuation :
      G.observed.InfoAction i information.1 →
        G.observed.PureProfile →
          FiniteLaw
            (G.observed.base.toArena.HistoryFrom
              G.observed.base.init) :=
    fun abstractAction pureProfile =>
      G.observed.base.toArena.stochasticHistoryLawFrom
        (BehavioralProfile.toHistoryPolicy G
          (pureProfile.toBehavioral
            G.observed))
        ⟨G.observed.base.next
            finish
            (abstractToConcrete
              abstractAction),
          root.2.append
            (suffix.snoc
              (abstractToConcrete
                abstractAction))⟩
        fuel
  refine bind_independent_observation posteriorProfile i (fun plan => plan information)
    continuation (fun a => G.observed.base.toArena.stochasticHistoryLawFrom
      (BehavioralProfile.toHistoryPolicy G behavioralProfile)
      ⟨_, root.2.append (suffix.snoc (abstractToConcrete a))⟩ fuel) ?_
  intro abstractAction conditionedPlanLaw hconditioned
  let updatedProfile : G.observed.MixedProfile :=
    Function.update posteriorProfile i conditionedPlanLaw
  have hposteriorUpdate :=
    profile.posteriorAfterDecisions_relative_snoc_of_mover
      G.observed root suffix i hmover' hdecision'
      abstractAction
  have hposteriorNext :
      ∀ j,
        profile.posteriorAfterDecisions
            G.observed
            (G.observed.relativeOwnDecisionHistories
              root
              ⟨G.observed.base.next finish
                  (abstractToConcrete abstractAction),
                root.2.append
                  (suffix.snoc
                    (abstractToConcrete abstractAction))⟩) j =
          some (updatedProfile j) := by
    intro j
    rw [hposteriorUpdate j]
    by_cases hji : j = i
    · subst j
      simp only [updatedProfile, Function.update_self]
      rw [hposteriorAtCurrent, Option.bind_some]
      simpa [information, current] using hconditioned
    · simp only [updatedProfile,
        Function.update_of_ne hji]
      exact hposterior j
  have ihAction :=
    ih
      (suffix :=
        suffix.snoc
          (abstractToConcrete
            abstractAction))
      (posteriorProfile := updatedProfile)
      hposteriorNext
  dsimp only at ihAction
  unfold
    ObservedGame.MixedProfile.pureProfileLaw
      at ihAction
  simpa [updatedProfile, currentPlanLaw, information,
    abstractToConcrete,
    behavioralProfile, current,
    continuation,
    Arena.History.append_snoc] using! ihAction

end Posterior

/-- Sequential posterior exposure of arbitrary mixed pure plans has exactly
the same bounded complete-history law as the root-scoped conditional
behavioral profile.

The theorem is strengthened over every suffix whose playerwise posterior is
present.  Its source law samples the supplied successful posterior plans
independently; its target keeps one behavioral strategy fixed from the original
root.  The caller-supplied behavioral profile is used only at information
states where conditioning is absent.  This is the induction invariant needed
for exact mixed-to-behavioral realization. -/
theorem posteriorMixedHistoryLawAlong_eq_behavioral
    [Fintype N] [LinearOrder N]
    [∀ (i : N) (information : G.observed.RepresentedInfo i),
      DecidableEq
        (G.observed.InfoAction i information.1)]
    [(state : G.observed.base.State) →
      Decidable
        (G.observed.base.isTerminal state)]
    (certificate : G.observed.RecallCertificate)
    (profile : G.observed.MixedProfile)
    (offPath : G.observed.BehavioralProfile)
    (root :
      G.observed.base.toArena.HistoryFrom
        G.observed.base.init)
    {finish : G.observed.base.State}
    (suffix :
      G.observed.base.toArena.History
        root.1 finish)
    (posteriorProfile : G.observed.MixedProfile)
    (hposterior :
      ∀ i,
        profile.posteriorAfterDecisions
            G.observed
            (G.observed.relativeOwnDecisionHistories
              root
              ⟨finish, root.2.append suffix⟩) i =
          some (posteriorProfile i))
    (fuel : ℕ) :
    let current :
        G.observed.base.toArena.HistoryFrom
          G.observed.base.init :=
      ⟨finish, root.2.append suffix⟩
    ((posteriorProfile.pureProfileLaw G.observed).bind
      (fun pureProfile =>
        G.observed.base.toArena.stochasticHistoryLawFrom
          (BehavioralProfile.toHistoryPolicy G
            (pureProfile.toBehavioral G.observed))
          current fuel)).Equivalent
      (G.observed.base.toArena.stochasticHistoryLawFrom
          (BehavioralProfile.toHistoryPolicy G
            (certificate.behavioralizeMixedProfileFrom
              G.observed root profile offPath))
        current fuel) := by
  induction fuel generalizing finish posteriorProfile with
  | zero =>
      simpa [Arena.stochasticHistoryLawFrom] using
        FiniteLaw.bind_pure_const_equivalent
          (posteriorProfile.pureProfileLaw G.observed)
          (⟨finish, root.2.append suffix⟩ :
            G.observed.base.toArena.HistoryFrom G.observed.base.init)
  | succ fuel ih =>
      let current :
          G.observed.base.toArena.HistoryFrom
            G.observed.base.init :=
        ⟨finish, root.2.append suffix⟩
      let behavioralProfile :
          G.observed.BehavioralProfile :=
        certificate.behavioralizeMixedProfileFrom
          G.observed root profile offPath
      change
        ((posteriorProfile.pureProfileLaw
          G.observed).bind
            (fun pureProfile =>
              G.observed.base.toArena.stochasticHistoryLawFrom
                (BehavioralProfile.toHistoryPolicy G
                  (pureProfile.toBehavioral
                    G.observed))
                current (fuel + 1))).Equivalent
          (G.observed.base.toArena.stochasticHistoryLawFrom
            (BehavioralProfile.toHistoryPolicy G
              behavioralProfile)
            current (fuel + 1))
      by_cases hterminal :
          G.observed.base.isTerminal current.1
      · simpa [Arena.stochasticHistoryLawFrom, hterminal] using
          FiniteLaw.bind_pure_const_equivalent
            (posteriorProfile.pureProfileLaw G.observed) current
      · cases hmover : G.observed.base.mover current.1 with
        | some i =>
            exact G.realizesAfter_player certificate profile offPath root
              (fun {_} suffix posterior h => ih suffix posterior h)
              suffix posteriorProfile hposterior i hmover hterminal
        | none =>
            rw [G.observed.base.toArena.stochasticHistoryLawFrom_succ_of_not_terminal
              (BehavioralProfile.toHistoryPolicy G behavioralProfile) current fuel hterminal]
            simp_rw [Arena.stochasticHistoryLawFrom, dite_eq_right hterminal]
            have hchanceSource
                (pureProfile :
                  G.observed.PureProfile) :
                BehavioralProfile.toHistoryPolicy
                    G
                    (pureProfile.toBehavioral
                      G.observed)
                    current hterminal =
                  G.chanceKernel current
                    ⟨hmover, hterminal⟩ :=
              BehavioralProfile.toHistoryPolicy_of_chance
                G
                (pureProfile.toBehavioral
                  G.observed)
                current hterminal hmover
            have hchanceTarget :
                BehavioralProfile.toHistoryPolicy
                    G behavioralProfile
                    current hterminal =
                  G.chanceKernel current
                    ⟨hmover, hterminal⟩ :=
              BehavioralProfile.toHistoryPolicy_of_chance
                G behavioralProfile
                current hterminal hmover
            simp_rw [hchanceSource]
            rw [hchanceTarget]
            apply FiniteLaw.Equivalent.trans
              (second :=
                (G.chanceKernel current
                  ⟨hmover, hterminal⟩).bind fun action =>
                    (posteriorProfile.pureProfileLaw G.observed).bind
                      fun pureProfile =>
                        G.observed.base.toArena.stochasticHistoryLawFrom
                          (BehavioralProfile.toHistoryPolicy G
                            (pureProfile.toBehavioral G.observed))
                          ⟨G.observed.base.next finish action,
                            root.2.append (suffix.snoc action)⟩ fuel)
            · exact FiniteLaw.bind_comm_equivalent
                (posteriorProfile.pureProfileLaw G.observed)
                (G.chanceKernel current ⟨hmover, hterminal⟩)
                (fun pureProfile action =>
                  G.observed.base.toArena.stochasticHistoryLawFrom
                    (BehavioralProfile.toHistoryPolicy G
                      (pureProfile.toBehavioral G.observed))
                    ⟨G.observed.base.next finish action,
                      root.2.append (suffix.snoc action)⟩ fuel)
            apply (FiniteLaw.Equivalent.refl
              (G.chanceKernel current ⟨hmover, hterminal⟩)).bind
            intro action
            have hrelative :
                G.observed.relativeOwnDecisionHistories
                    root
                    ⟨G.observed.base.next
                        finish action,
                      (root.2.append suffix).snoc
                        action⟩ =
                  G.observed.relativeOwnDecisionHistories
                    root current := by
              funext i
              apply
                (G.observed.relativeOwnDecisionHistories_snoc_of_not_mover
                  root suffix action i)
              simp [current, hmover]
            have hposteriorAction :
                ∀ j,
                  profile.posteriorAfterDecisions
                      G.observed
                      (G.observed.relativeOwnDecisionHistories
                        root
                        ⟨G.observed.base.next finish action,
                          root.2.append (suffix.snoc action)⟩) j =
                    some (posteriorProfile j) := by
              intro j
              rw [Arena.History.append_snoc, hrelative]
              exact hposterior j
            have ihAction :=
              ih
                (suffix := suffix.snoc action)
                (posteriorProfile := posteriorProfile)
                hposteriorAction
            dsimp only at ihAction
            change
              ((posteriorProfile.pureProfileLaw
                G.observed).bind
                  (fun pureProfile =>
                    G.observed.base.toArena.stochasticHistoryLawFrom
                      (BehavioralProfile.toHistoryPolicy G
                        (pureProfile.toBehavioral
                          G.observed))
                      ⟨G.observed.base.next
                          finish action,
                        root.2.append
                          (suffix.snoc action)⟩
                      fuel)).Equivalent
                (G.observed.base.toArena.stochasticHistoryLawFrom
                  (BehavioralProfile.toHistoryPolicy G
                    behavioralProfile)
                  ⟨G.observed.base.next
                      finish action,
                    root.2.append
                      (suffix.snoc action)⟩
                  fuel)
            simpa [behavioralProfile, current,
              Arena.History.append_snoc] using
                ihAction

/-- Finite rational mixed-to-behavioral realization at every finite
execution depth, without a finite information-state hypothesis.

This is the implemented Kuhn boundary beyond finite information carriers.
The mixed carrier is a `FiniteLaw` over complete pure plans, the player type
is finite, and the conclusion is `FiniteLaw.Equivalent` of bounded
complete-history laws at one selected root.
The theorem permits infinitely many information states and arbitrarily long
plays, but it does not assert equality of an infinite path measure or an
arbitrary-measure realization. See [Kuhn 1953, §4 and Thm. 4] for the finite
perfect-recall theorem. -/
theorem finiteLawMixedToBehavioral_boundedHistoryLaw
    [Fintype N] [LinearOrder N]
    [∀ (i : N) (information : G.observed.RepresentedInfo i),
      DecidableEq
        (G.observed.InfoAction i information.1)]
    [(state : G.observed.base.State) →
      Decidable
        (G.observed.base.isTerminal state)]
    (certificate : G.observed.RecallCertificate)
    (profile : G.observed.MixedProfile)
    (offPath : G.observed.BehavioralProfile)
    (current :
      G.observed.base.toArena.HistoryFrom
        G.observed.base.init)
    (fuel : ℕ) :
    (G.mixedStoppedHistoryLawFrom
        profile current fuel).Equivalent
      (G.observed.base.toArena.stochasticHistoryLawFrom
        (BehavioralProfile.toHistoryPolicy G
          (certificate.behavioralizeMixedProfileFrom
            G.observed current profile offPath))
        current fuel) := by
  have hrelative :
      G.observed.relativeOwnDecisionHistories
          current current =
        fun _ => [] := by
    funext i
    exact
      G.observed.relativeOwnDecisionHistories_self
        current i
  have hposteriorRoot :
      ∀ i,
        profile.posteriorAfterDecisions
            G.observed
            (G.observed.relativeOwnDecisionHistories
              current current) i =
          some (profile i) := by
    intro i
    rw [hrelative]
    rfl
  have hrealization :=
    G.posteriorMixedHistoryLawAlong_eq_behavioral
      certificate profile offPath current
      (Arena.History.nil :
        G.observed.base.toArena.History
          current.1 current.1)
      profile hposteriorRoot fuel
  dsimp only at hrealization
  rw [Arena.History.append_nil] at hrealization
  simpa [mixedStoppedHistoryLawFrom]
    using hrealization

/-- Root-scoped conditional behavioralization preserves the complete bounded
optional-payoff law of every arbitrary mixed profile. -/
theorem mixedToBehavioral_stoppedPayoffLawFrom
    [Fintype N] [LinearOrder N]
    [∀ (i : N) (information : G.observed.RepresentedInfo i),
      DecidableEq
        (G.observed.InfoAction i information.1)]
    [(state : G.observed.base.State) →
      Decidable
        (G.observed.base.isTerminal state)]
    (certificate : G.observed.RecallCertificate)
    (profile : G.observed.MixedProfile)
    (offPath : G.observed.BehavioralProfile)
    (current :
      G.observed.base.toArena.HistoryFrom
        G.observed.base.init)
    (fuel : ℕ) :
    (G.mixedStoppedPayoffLawFrom
        profile current fuel).Equivalent
      (G.behavioralStoppedPayoffLawFrom
        (certificate.behavioralizeMixedProfileFrom
          G.observed current profile offPath)
        current fuel) := by
  apply FiniteLaw.Equivalent.trans
    (second := (G.mixedStoppedHistoryLawFrom
      profile current fuel).map G.stoppedPayoffAtHistory)
  · exact FiniteLaw.Equivalent.of_eq
      (G.mixedStoppedPayoffLawFrom_eq_map_history
        profile current fuel)
  exact (G.finiteLawMixedToBehavioral_boundedHistoryLaw
    certificate profile offPath current fuel).map G.stoppedPayoffAtHistory

/-- Pruning zero-weight plans before recursive execution leaves the payoff
distribution unchanged. Both profiles are constructed at the same fixed
root, even when their action laws are evaluated at a later history. -/
theorem prunedMixedToBehavioral_stoppedPayoffLawFrom
    [DecidableEq N]
    [(state : G.observed.base.State) → Decidable (G.observed.base.isTerminal state)]
    (h : G.observed.FiniteKuhnHypotheses)
    (profile : G.observed.MixedProfile) (offPath : G.observed.BehavioralProfile)
    (root current : G.observed.base.toArena.HistoryFrom G.observed.base.init)
    (fuel : ℕ) :
    (G.behavioralStoppedPayoffLawFrom
       (h.prunedMixedToBehavioralProfileAt G.observed root profile offPath) current fuel).Equivalent
      (G.behavioralStoppedPayoffLawFrom
       (h.mixedToBehavioralProfileAt G.observed root profile offPath) current fuel) := by
  let left := h.prunedMixedToBehavioralProfileAt G.observed root profile offPath
  let right := h.mixedToBehavioralProfileAt G.observed root profile offPath
  have step (history : G.observed.base.toArena.HistoryFrom G.observed.base.init)
      (live : ¬ G.observed.base.isTerminal history.1) :
      (BehavioralProfile.toHistoryPolicy G left history live).Equivalent
        (BehavioralProfile.toHistoryPolicy G right history live) := by
    cases hm : G.observed.base.mover history.1 with
    | none =>
      rw [BehavioralProfile.toHistoryPolicy_of_chance G left history live hm,
          BehavioralProfile.toHistoryPolicy_of_chance G right history live hm]
      exact .refl _
    | some i =>
      rw [BehavioralProfile.toHistoryPolicy_of_mover G left history live i hm,
          BehavioralProfile.toHistoryPolicy_of_mover G right history live i hm]
      let hd := G.observed.base.toArena.isDecision_of_not_isTerminal history.1 live
      exact (h.prunedMixedToBehavioralProfileAt_equivalent G.observed root profile offPath i
        (G.observed.representedInfoAt history i hm hd)).map (G.observed.actionEquiv history i hm hd)
  unfold behavioralStoppedPayoffLawFrom
  apply FiniteLaw.Equivalent.map
  induction fuel generalizing current with
  | zero => exact .refl _
  | succ fuel ih =>
    by_cases ht : G.observed.base.isTerminal current.1
    · rw [Arena.stochasticHistoryLawFrom_succ_of_terminal _ _ _ ht,
          Arena.stochasticHistoryLawFrom_succ_of_terminal _ _ _ ht]
      exact .refl _
    · rw [Arena.stochasticHistoryLawFrom_succ_of_not_terminal _ _ _ ht,
          Arena.stochasticHistoryLawFrom_succ_of_not_terminal _ _ _ ht]
      exact (step current ht).bind fun action => ih _


end ExtensiveGame.ObservedChanceGame
