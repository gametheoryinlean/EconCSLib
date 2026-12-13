/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.Continuation.Simulation
public import Mathlib.Data.Nat.Basic

/-!
# A third button with an old outcome

A player may accept or decline an offer. A new interface also allows the
player to skip the question. Skipping counts as declining. We prove that
acceptance remains Nash when it pays one and declining pays zero.

The proof matches each possible deviation by its outcome. In particular
the skip button needs a witness even though no old strategy maps to it.
The last example keeps every strategy but misses a root where declining pays more.
-/

@[expose] public section

namespace Examples.DeviationCoverage

/-- The original two buttons choose the outcome directly. -/
def original : GameForm Unit where
  Strategy _ := Bool
  Outcome := Bool
  outcome s := s ()

/-- Skipping the question produces the same outcome as declining. -/
def extended : GameForm Unit where
  Strategy _ := Option Bool
  Outcome := Bool
  outcome s := (s ()).getD false

/-- Keep each original button and the outcome it produces. -/
def inclusion : original.Hom extended where
  strategyMap _ b := some b
  outcomeMap b := b
  map_outcome _ := rfl

/-- No original button becomes the new skip button. -/
theorem not_surjective : ¬ inclusion.StrategySurjective := by
  intro h
  obtain ⟨b, hb⟩ := h () none
  change some b = none at hb
  cases hb

/-- Match all three deviations. For a skip, use the old decline button. -/
theorem covers (s : original.Profile) : inclusion.OutcomeDeviationCompleteAt s := by
  intro i b
  cases i
  change Option Bool at b
  refine ⟨b.getD false, ?_⟩
  rfl

/-- The offer pays one on acceptance and zero otherwise. -/
def payoff (accepted : Bool) (_ : Unit) : ℕ := if accepted then 1 else 0

/-- In the original game neither deviation can earn more than one. -/
theorem accept_isNash : original.IsNash payoff (fun _ => true) := by
  intro i b
  cases i
  change Bool at b
  cases b <;> simp [original, GameForm.deviate, payoff]

/-- The new menu preserves optimality, including against a switch to skip. -/
theorem accept_isNash_extended :
    extended.IsNash payoff (inclusion.mapProfile (fun _ => true)) :=
  accept_isNash.map_of_outcomeDeviationCompleteAt inclusion
    (fun _ _ => rfl) (covers _)

/-- Offer the same menu at every root of type `R`. -/
def menu (G : GameForm Unit) (R : Type) : ContinuationGameForm Unit where
  Root := R
  IsDeclaredRoot _ := True
  Strategy := G.Strategy
  Outcome := G.Outcome
  outcome _ := G.outcome

/-- Relate the original offer to both copies. No function from the single
source root could cover the two target roots. -/
def copies : (menu original Unit).Simulation (menu extended Bool) where
  RootRel _ _ := True
  strategyMap := inclusion.strategyMap
  outcomeMap := inclusion.outcomeMap
  map_declaredRoot _ _ _ := Iff.rfl
  map_outcome _ _ _ := inclusion.map_outcome

/-- Acceptance is optimal at both roots. The relation covers both menus
and the same deviation witnesses work at either one. -/
theorem accept_isNash_both :
    (menu extended Bool).IsNashOnRoots (fun _ => payoff)
      (copies.mapProfile (fun _ => true)) := by
  have h : (menu original Unit).IsNashOnRoots (fun _ => payoff) (fun _ => true) :=
    fun _ _ => accept_isNash
  exact h.mapSimulation_of_outcomeDeviationCompleteAt copies
    (fun _ _ _ _ _ => rfl) (fun _ _ => ⟨(), trivial⟩)
    (fun _ _ _ _ => covers (fun _ => true))

/-- Keep both original buttons but map the source root only to the first offer. -/
def firstOnly : (menu original Unit).Hom (menu original Bool) where
  rootMap _ := false
  strategyMap _ := id
  outcomeMap := id
  map_declaredRoot _ _ := trivial
  map_outcome _ _ := rfl

/-- The second offer pays for declining instead of accepting. -/
def offerPayoff (second accepted : Bool) : Unit → ℕ :=
  payoff (if second then !accepted else accepted)

/-- Even surjectivity on strategies cannot replace coverage of declared roots.
The utilities agree on the image, but declining earns one at the omitted root. -/
theorem missing_root :
    firstOnly.StrategySurjective ∧
    firstOnly.UtilityCompatible (fun _ => payoff) offerPayoff ∧
    ¬ firstOnly.DeclaredRootSurjective ∧
    (menu original Unit).IsNashOnRoots (fun _ => payoff) (fun _ => true) ∧
    ¬ (menu original Bool).IsNashOnRoots offerPayoff (firstOnly.mapProfile (fun _ => true)) := by
  refine ⟨fun _ b => ⟨b, rfl⟩, fun _ _ _ => rfl, ?_, fun _ _ => accept_isNash, ?_⟩
  · intro h
    obtain ⟨_, _, heq⟩ := h true trivial
    cases heq
  · intro h
    have bad := h true trivial () false
    change 1 ≤ (0 : ℕ) at bad
    exact Nat.not_succ_le_zero 0 bad

end Examples.DeviationCoverage
