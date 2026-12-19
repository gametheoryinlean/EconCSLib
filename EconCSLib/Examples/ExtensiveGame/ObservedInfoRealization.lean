/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Finite
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law.Discrete

/-!
# Decision-information realization regressions

The raw observed-game carrier intentionally permits abstract information
coordinates. This file demonstrates why standard EFG models must state
`AllDecisionInfoRepresented`, then checks that the complete-information
presentation supplies the certificate.
-/

@[expose] public section

namespace EconCSLib.Examples.ExtensiveGame.ObservedInfoRealization

/-- A one-state, one-action looping decision problem. -/
def loopingBase : ControlledGame Unit where
  State := Unit
  Action := fun _ => Unit
  next := fun _ _ => ()
  init := ()
  mover := fun _ => some ()

/-- Add one unrealized information value (`true`) with no abstract action.

All concrete decision histories map to `false`, whose action type is `Unit`,
so the local `actionEquiv` law remains satisfied. -/
def withJunkInfo :
    _root_.ExtensiveGame.ControlledObservedGame Unit where
  base := loopingBase
  Observation := fun _ => Unit
  PublicObservation := Unit
  observe := fun _ _ => ()
  publicObserve := fun _ => ()
  publicOf := fun _ _ => ()
  observe_public := fun _ _ => rfl
  InfoState := fun _ => Bool
  infoObserve := fun _ _ => ()
  infoAt := fun _ _ _ _ => false
  infoAt_observe := fun _ _ _ _ => rfl
  InfoAction := fun _ information =>
    if information then PEmpty else Unit
  actionEquiv := fun _ _ _ _ => Equiv.refl Unit

/-- The unrealized empty-action coordinate empties the raw strategy carrier.
This is the intended negative regression: the wide carrier alone makes no
standard-EFG well-formedness claim. -/
theorem no_pureStrategy_with_junk :
    ¬ Nonempty (withJunkInfo.RawPureStrategy ()) := by
  rintro ⟨strategy⟩
  exact PEmpty.elim (strategy true)

/-- The empty action type at `true` does not block strategies on real decisions. -/
theorem representedProfile_with_junk : Nonempty withJunkInfo.PureProfile :=
  _root_.ExtensiveGame.ControlledObservedGame.nonempty_pureProfile

/-- The negative example cannot satisfy the explicit no-junk certificate. -/
theorem junk_not_allDecisionInfoRepresented :
    ¬ withJunkInfo.AllDecisionInfoRepresented := by
  intro hrepresented
  rcases hrepresented () true with ⟨witness⟩
  have hfalse : false = true := witness.infoAt_eq
  cases hfalse

/-- The canonical complete-information adapter has exactly the represented
decision histories as its information carrier. -/
theorem completeInformation_has_no_junk :
    (_root_.ExtensiveGame.ControlledObservedGame.completeInformation
      loopingBase).AllDecisionInfoRepresented :=
  _root_.ExtensiveGame.ControlledObservedGame.completeInformation_allDecisionInfoRepresented
    loopingBase

/-- The realization certificate is sufficient to recover an inhabited raw
pure-profile carrier, with no terminal-mover normalization assumption. -/
theorem completeInformation_has_pureProfile :
    Nonempty
      (_root_.ExtensiveGame.ControlledObservedGame.completeInformation
        loopingBase).RawPureProfile :=
  completeInformation_has_no_junk.nonempty_pureProfile

/-- A one-state terminal counterpart of the decision loop. -/
def stopped : _root_.ExtensiveGame.ControlledObservedGame Unit :=
  .completeInformation {
    State := Unit
    Action := fun _ => Empty
    next := fun _ a => nomatch a
    init := ()
    mover := fun _ => none }

/-- A rooted history map can erase every step of a nonterminating loop. -/
def collapse (_ : withJunkInfo.base.History) : stopped.base.History :=
  ⟨(), Arena.History.nil⟩

example : collapse ⟨(), Arena.History.nil⟩ = ⟨stopped.base.init, Arena.History.nil⟩ := rfl

example : ¬ _root_.ExtensiveGame.ControlledObservedGame.PreservesRootAndTerminality
    (G := withJunkInfo) (H := stopped) collapse := by
  intro cert
  exact ((cert.terminal_iff ⟨(), Arena.History.nil⟩).mpr ⟨Empty.elim⟩).false ()

/-- A single action is available at every represented decision of the loop. -/
abbrev loop := _root_.ExtensiveGame.ControlledObservedGame.completeInformation loopingBase

/-- Explicit order on the available actions. -/
def ordered : loop.ActionPresentation :=
  fun _ _ => ⟨0, ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => by omega⟩⟩

example : ordered.firstProfile ()
    (loop.representedInfoAt ⟨(), Arena.History.nil⟩ () rfl ⟨()⟩) = () := rfl

end EconCSLib.Examples.ExtensiveGame.ObservedInfoRealization
