/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite
import EconCSLib.GameTheory.ExtensiveGame.ImperfectInformation
import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.KernelWeakSimulation
import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.StochasticNaturality

/-!
# Clients of the structural, execution and relation layers

Two states encode the same information-set choice with opposite bits.
The next examples exercise history transport and stochastic action
matching.
-/

namespace ExtensiveGameClients

private def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- One player sees one information set. The state determines the encoding
of the action, which the player cannot observe. -/
private abbrev game : FiniteImperfectGame Unit Unit where
  State := Bool
  InfoSet := Unit
  InfoAction := fun _ => Bool
  Action := fun _ => Bool
  next := fun state _ => !state
  init := false
  mover := fun _ => some ()
  info := fun _ => some ()
  actionEquiv := fun state _ _ => if state then flip else Equiv.refl _
  payoff := fun _ _ => ()

private def choose : game.PureStrategy () := fun _ => true

example : FiniteImperfectGame.PureStrategy.actionAt game choose
    (s := false) (k := ()) rfl rfl = true := rfl

example : FiniteImperfectGame.PureStrategy.actionAt game choose
    (s := true) (k := ()) rfl rfl = false := rfl

example (σ : game.PureStrategy ()) :
    FiniteImperfectGame.PureStrategy.actionAt game σ (s := false) (k := ()) rfl rfl =
      !(FiniteImperfectGame.PureStrategy.actionAt game σ (s := true) (k := ()) rfl rfl) :=
  game.actionAt_same_info σ (s := false) (t := true) (k := ()) rfl rfl rfl rfl

example {A B C : Arena} (f : A.Hom B) (g : B.Hom C) {s t : A.State}
    (h : A.History s t) :
    (g.comp f).mapHistory h = g.mapHistory (f.mapHistory h) :=
  Arena.Hom.comp_mapHistory g f h

example {A : KernelArena} (s : A.State) (a : A.Action s) :
    ((KernelArena.Hom.id A).toSimulation.match_action
      (s := s) (t := s) rfl a).1 = a := rfl

/-- Bounded stochastic execution commutes with an isomorphism of history
unfoldings, stated through dot notation on the isomorphism. -/
example {A B : Arena} {s : A.State} {t : B.State}
    [(state : A.State) → Decidable (A.IsTerminal state)]
    [(state : B.State) → Decidable (B.IsTerminal state)]
    (e : (A.unfoldFrom s).Iso (B.unfoldFrom t))
    (sourcePolicy : A.StochasticHistoryPolicy s)
    (targetPolicy : B.StochasticHistoryPolicy t)
    (hpolicy : ∀ (history : A.HistoryFrom s) (hsource : ¬ A.IsTerminal history.1)
      (htarget : ¬ B.IsTerminal (e.stateEquiv history).1),
      (sourcePolicy history hsource).map (e.actionEquiv history) =
        targetPolicy (e.stateEquiv history) htarget)
    (current : A.HistoryFrom s) (fuel : ℕ) :=
  e.map_stochasticHistoryLawFrom sourcePolicy targetPolicy hpolicy current fuel

end ExtensiveGameClients
