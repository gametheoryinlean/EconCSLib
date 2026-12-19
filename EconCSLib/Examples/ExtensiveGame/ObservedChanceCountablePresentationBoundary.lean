/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Examples.ExtensiveGame.ObservedChanceKernelBridgeBoundary
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Countable
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.EffectiveBehavioralProfile

/-!
# Effective countable observed-chance presentation regression

This regression supplies actual history/action encodings and exercises the
executable terminal/player tag selector on the absent-minded three-rung game.
The analytic presentation is an explicit parameter: countability alone is not
an algorithm for producing measurable kernels. Its existing certification
theorems still preserve recurring information and the exact stopped-history
law, without a second presentation constructor.

The second game has two occurrences of one Boolean decision followed by
a fair chance move. It tests clock dependence, the chance classifier, and
rejection of a chance tag at a player decision.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Examples.ObservedChanceCountablePresentationBoundary

open Examples.AbsentMinded
open Examples.ObservedChanceKernelBridgeBoundary
open ExtensiveGame
open MeasurableKernelArena

local macro "finiteLawMeasureTop(" law:term ")" : term =>
  `(($law).atoms.foldr
      (fun atom rest =>
        (atom.2 : ENNReal) • @Measure.dirac _ ⊤ atom.1 + rest)
      0)

/-- The unique complete history ending at the terminal rung. -/
def lastHistory :
    base.toArena.HistoryFrom base.init :=
  ⟨Rung.s2, secondDecision.2.snoc ()⟩

/-- Every complete history of the three-rung game is one of its three
prefixes. -/
theorem history_classify
    (history : base.toArena.HistoryFrom base.init) :
    history = firstDecision ∨
      history = secondDecision ∨
      history = lastHistory := by
  rcases history with ⟨state, path⟩
  refine Arena.History.rec
    (motive := fun state path =>
      (⟨state, path⟩ : base.toArena.HistoryFrom base.init) =
          firstDecision ∨
        (⟨state, path⟩ : base.toArena.HistoryFrom base.init) =
            secondDecision ∨
        (⟨state, path⟩ : base.toArena.HistoryFrom base.init) =
          lastHistory)
    ?_ ?_ path
  · exact Or.inl rfl
  · intro state path action ih
    rcases ih with hfirst | hsecond | hlast
    · cases hfirst
      cases action
      exact Or.inr (Or.inl rfl)
    · cases hsecond
      cases action
      exact Or.inr (Or.inr rfl)
    · cases hlast
      exact PEmpty.elim action

/-- An executable enumeration of the three complete histories. -/
def historyCover :
    Fin 3 → base.toArena.HistoryFrom base.init
  | 0 => firstDecision
  | 1 => secondDecision
  | 2 => lastHistory

theorem historyCover_surjective :
    Function.Surjective historyCover := by
  intro history
  rcases history_classify history with hfirst | hsecond | hlast
  · exact ⟨0, hfirst.symm⟩
  · exact ⟨1, hsecond.symm⟩
  · exact ⟨2, hlast.symm⟩

/-- A concrete encoder and partial decoder, not an encoding selected from a
countability proof. -/
instance baseHistoryEncoding :
    Encodable (base.toArena.HistoryFrom base.init) where
  encode history := match history.1 with
    | .s0 => 0
    | .s1 => 1
    | .s2 => 2
  decode
    | 0 => some firstDecision
    | 1 => some secondDecision
    | 2 => some lastHistory
    | _ => none
  encodek history := by
    rcases history_classify history with hfirst | hsecond | hlast
    · subst history; rfl
    · subst history; rfl
    · subst history; rfl

instance gameHistoryEncoding :
    Encodable
      (game.observed.base.toArena.HistoryFrom
        game.observed.base.init) := by
  change Encodable (base.toArena.HistoryFrom base.init)
  infer_instance

instance gameLocalActionEncoding
    (history :
      game.observed.base.toArena.HistoryFrom
        game.observed.base.init) :
    Encodable (game.observed.base.Action history.1) := by
  change Encodable (rungAction history.1)
  cases history.1 <;> simp only [rungAction] <;> infer_instance

private def informationTag :
    ObservedChanceGame.CountableInformation game → Nat
  | .terminal => 0
  | .player _ => 1
  | .chance _ _ => 2

/-- Kernel reduction checks the two recurring decisions and then termination. -/
example :
    (informationTag (ObservedChanceGame.CountablePresentation.informationAtHistory
        game firstDecision),
      informationTag (ObservedChanceGame.CountablePresentation.informationAtHistory
        game secondDecision),
      informationTag (ObservedChanceGame.CountablePresentation.informationAtHistory
        game lastHistory)) = (1, 1, 0) := by
  decide +kernel

/-- The explicit decoder fails outside its finite domain. -/
example :
    (Encodable.decode
      (α := game.observed.base.toArena.HistoryFrom game.observed.base.init)
      3).isNone = true := by
  decide +kernel

variable (presentation : game.AnalyticPresentation)

/-- The two recurring player histories use exactly the same canonical
abstract action law because their original information states agree. -/
theorem recurring_player_abstract_law_eq :
    (presentation.toPolicy profile).abstractKernel 0
        (presentation.information.informationAt 0 firstPrefix) =
      (presentation.toPolicy profile).abstractKernel 0
        (presentation.information.informationAt 0 secondPrefix) := by
  exact
    presentation.abstractKernel_eq_of_player_infoAt_eq
      profile 0 firstPrefix secondPrefix 0
      rfl firstPrefix_nonterminal
      rfl secondPrefix_nonterminal
      infoState_recurs

/-- The supplied certified presentation compiles exactly to the concrete
history action kernel at every finite event prefix. -/
theorem compiled_kernel_exact
    (time : ℕ)
    (events : game.AnalyticHistoryArena.EventPrefix time) :
      (presentation.toPolicy profile).toEventHistoryActionPolicy.kernel
        time events =
      (ExtensiveGame.ObservedChanceGame.BehavioralProfile.toHistoryKernelPolicy
        game profile).toMeasurable.kernel
        (MeasurableKernelArena.latestEventState time events) :=
  presentation.compiled_kernel profile time events

/-- The supplied presentation recovers the exact two-step stopped
complete-history law. -/
theorem two_step_state_law_exact :
    Measure.map
        (fun path : ℕ → game.AnalyticHistoryArena.State => path 2)
        (EventHistoryActionPolicy.statePathMeasure
          (presentation.toPolicy profile).toEventHistoryActionPolicy
            (game.observed.base.toArena.historyKernelArena
              game.observed.base.init).toMeasurable_measurableSet_terminalSet
            firstDecision) =
      finiteLawMeasureTop(
        game.observed.base.toArena.stochasticHistoryLawFrom
          (ExtensiveGame.ObservedChanceGame.BehavioralProfile.toHistoryPolicy
            game profile)
          firstDecision 2) :=
  presentation.compiled_finite_state_law
    profile 2 firstDecision

end Examples.ObservedChanceCountablePresentationBoundary

namespace Examples.RepeatedChoice

open ExtensiveGame ObservedChanceGame

/-- Two visits to one information set, then a fair choice of states 3 and 4.
Later moves keep the chosen state. -/
abbrev observed : ObservedGame Unit Unit where
  base := {
    State := ℕ
    Action := fun _ => Bool
    next := fun state action => if state < 2 then state + 1
      else if state = 2 then (if action then 4 else 3) else state
    init := 0
    mover := fun state => if state < 2 then some () else none
    payoff := fun _ _ => () }
  Observation := fun _ => Unit
  PublicObservation := Unit
  observe := fun _ _ => ()
  publicObserve := fun _ => ()
  publicOf := fun _ _ => ()
  observe_public := fun _ _ => rfl
  InfoState := fun _ => Unit
  infoObserve := fun _ _ => ()
  infoAt := fun _ _ _ _ => ()
  infoAt_observe := fun _ _ _ _ => rfl
  InfoAction := fun _ _ => Bool
  actionEquiv := fun _ _ _ _ => Equiv.refl Bool

/-- Both chance actions have positive weight. -/
def coin : FiniteLaw Bool where
  atoms := [(false, 1 / 2), (true, 1 / 2)]
  normalized := by decide +kernel

/-- The observed game fixes the fair coin at all chance histories. -/
abbrev game : ObservedChanceGame Unit Unit := .withChanceKernel observed fun _ _ => coin

/-- The complete histories serve as executable states. -/
abbrev arena := observed.finiteKernelHistoryArena

/-- Realize Boolean choices directly at player histories, and use the fair
coin independently of the abstract draw at chance histories. -/
def presentation : arena.EffectiveKernelPresentation where
  information := ⟨fun _ => Unit, fun _ _ => ()⟩
  realization := ⟨fun _ => Bool, fun _ history _ action =>
    if history.latestState.1 < 2 then FiniteLaw.pure action else coin⟩
  terminalDecision := fun _ => isFalse fun h => h.false false
  isChance := fun _ history => decide (¬ history.latestState.1 < 2)
  chanceLaw := fun _ _ _ => coin

/-- The live classifier agrees with the mover at every history. -/
theorem classifiesChance : observed.ClassifiesChance presentation := by
  intro time history _
  simp [presentation, observed]

/-- A time-indexed policy chooses false on its first visit and true on its second. -/
def byTime : KernelArena.EffectiveKernelBehavioralProfile presentation where
  abstractLaw? := fun time _ => some (FiniteLaw.pure (time != 0))
  terminal_none := fun _ _ h => (h.false false).elim
  nonterminal_isSome := fun _ _ _ => rfl
  chance_equivalent := by
    intro time history live h
    have hchance : ¬ history.latestState.1 < 2 := of_decide_eq_true h
    apply FiniteLaw.Equivalent.of_eq
    simpa [presentation, hchance, -FiniteLaw.pure_bind] using!
      FiniteLaw.pure_bind (time != 0) (fun _ => coin)

/-- The initial complete history. -/
def first : arena.EventPrefix 0 := .initial ⟨0, .nil⟩

/-- The second visit, after selecting false. -/
def second : arena.EventPrefix 1 :=
  first.snoc (.after first.latestState false ⟨1, first.latestState.2.snoc false⟩)

/-- The chance prefix after the second visit. -/
def chance : arena.EventPrefix 2 :=
  second.snoc (.after second.latestState true ⟨2, second.latestState.2.snoc true⟩)

/-- After two decisions the fair chance step reaches each successor with mass one half. -/
theorem fair_successors :
    (byTime.finitePrefixLawFrom 0 first 3).eventMass (fun h => h.latestState.1 == 3) = 1 / 2 ∧
    (byTime.finitePrefixLawFrom 0 first 3).eventMass (fun h => h.latestState.1 == 4) = 1 / 2 := by
  decide +kernel

/-- A classifier which suppresses chance everywhere violates the certificate. -/
theorem always_false_rejected :
    ¬ observed.ClassifiesChance { presentation with isChance := fun _ _ => false } := by
  intro h
  exact Bool.false_ne_true ((h 2 chance (fun x => x.false false)).mpr rfl)

/-- A chance-tagged action cannot be selected at the initial player history. -/
theorem wrong_tag_rejected [DecidableEq (CountableInformation game)] :
    CountablePresentation.realizedAction game first.latestState (fun h => h.false false)
      (CountablePresentation.chanceAction game chance.latestState
        ⟨rfl, fun h => h.false false⟩ true) = none := by
  simp [CountablePresentation.realizedAction, CountablePresentation.chanceAction, game, observed,
    first, KernelArena.EventPrefix.latestState, KernelArena.EventPrefix.latest,
    KernelArena.EventPrefix.initial, KernelArena.PathEvent.state, KernelArena.PathEvent.initial]

/-- No single original behavioral profile implements these two time-dependent choices. -/
theorem no_original_profile :
    ¬ ∃ original : observed.BehavioralProfile,
      (original.actionLawAt observed first.latestState () rfl (fun h => h.false false)).Equivalent
        (byTime.compiledPolicy 0 first (fun h => h.false false)) ∧
      (original.actionLawAt observed second.latestState () rfl (fun h => h.false false)).Equivalent
        (byTime.compiledPolicy 1 second (fun h => h.false false)) := by
  rintro ⟨original, hfirst, hsecond⟩
  have hs :
      original.actionLawAt observed first.latestState () rfl (fun h => h.false false) =
      original.actionLawAt observed second.latestState () rfl (fun h => h.false false) := rfl
  rw [hs] at hfirst
  have h := (hfirst.symm.trans hsecond).eventMass id
  exact (by decide +kernel : (byTime.compiledPolicy 0 first
    (fun h => h.false false)).eventMass id ≠ (byTime.compiledPolicy 1 second
      (fun h => h.false false)).eventMass id) h

end Examples.RepeatedChoice
