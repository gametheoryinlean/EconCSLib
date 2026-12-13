/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.Basic
public import Mathlib.Data.Nat.Basic

/-!
# A third button with an old outcome

A player may accept or decline an offer. A new interface also allows the
player to skip the question. Skipping counts as declining. We prove that
acceptance remains Nash when it pays one and declining pays zero.

The proof matches each possible deviation by its outcome. In particular
the skip button needs a witness even though no old strategy maps to it.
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

end Examples.DeviationCoverage
