/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.ImperfectInformation

/-!
# A hidden root choice

Player 0 moves left or right. Player 1 cannot tell which move was made and
then stops. Both of player 1's states lie in one information set, so the game
supplies the same abstract action type there and an equivalence to each
state's concrete actions. The checks below verify the information-set
well-formedness package. The root is deliberately unlabeled, so the raw
strategy records only player 1’s response. A full profile also needs a
choice for the root.
-/

@[expose] public section

namespace Examples.HiddenChoice

/-- The two players. -/
inductive Player
  | P0
  | P1
  deriving DecidableEq

/-- Root, the two indistinguishable states of player 1, and the end. -/
inductive State
  | root
  | left
  | right
  | stop
  deriving DecidableEq

instance : Fintype State :=
  ⟨⟨[State.root, State.left, State.right, State.stop], by decide⟩,
    fun x => by cases x <;> decide⟩

/-- Player 1's single information set. -/
inductive Info
  | hiddenChoice
  deriving DecidableEq

/-- Player 0's two moves at the root. -/
inductive RootAction
  | L
  | R
  deriving DecidableEq

/-- Player 1's only move. -/
inductive P1Action
  | Stop
  deriving DecidableEq

/-- Concrete legal actions at each state. -/
abbrev action : State → Type
  | .root => RootAction
  | .left => P1Action
  | .right => P1Action
  | .stop => PEmpty

/-- Information-set labels: only player 1's two states carry one. -/
def info : State → Option Info
  | .left => some .hiddenChoice
  | .right => some .hiddenChoice
  | _ => none

/-- Player 1's abstract action type is its concrete action type at both
states of the information set. -/
def actionEquiv :
    (s : State) → (k : Info) → info s = some k → P1Action ≃ action s
  | .left, .hiddenChoice, _ => Equiv.refl _
  | .right, .hiddenChoice, _ => Equiv.refl _

/-- The hidden-choice game with zero payoffs. -/
def tiny : FiniteImperfectGame Player ℤ where
  State := State
  InfoSet := Info
  InfoAction := fun _ => P1Action
  Action := action
  next
    | .root, RootAction.L => .left
    | .root, RootAction.R => .right
    | .left, P1Action.Stop => .stop
    | .right, P1Action.Stop => .stop
  init := .root
  mover
    | .root => some .P0
    | .left => some .P1
    | .right => some .P1
    | .stop => none
  info := info
  actionEquiv := actionEquiv
  payoff _ _ := 0

theorem tiny_same_mover : tiny.SameMoverOnInfo := by
  intro s t k hs ht
  cases s <;> cases t <;> cases k <;> simp [tiny, info] at hs ht ⊢

theorem tiny_no_chance_on_info : tiny.NoChanceOnDecisionInfo := by
  intro s k hs
  cases s <;> cases k <;> simp [tiny, info] at hs ⊢

theorem tiny_infoWellFormed : tiny.InfoWellFormed :=
  ⟨tiny_same_mover, tiny_no_chance_on_info⟩

/-- Player 1's prescribed actions at the two hidden states agree. -/
example (σ : tiny.PureStrategy .P1) :
    FiniteImperfectGame.PureStrategy.actionAt tiny σ
        (s := State.left) (k := Info.hiddenChoice) rfl rfl (fun h => h.false P1Action.Stop) =
      FiniteImperfectGame.PureStrategy.actionAt tiny σ
        (s := State.right) (k := Info.hiddenChoice) rfl rfl (fun h => h.false P1Action.Stop) :=
  tiny.actionAt_same_info σ (s := State.left) (t := State.right)
    (k := Info.hiddenChoice) rfl rfl rfl rfl
    (fun h => h.false P1Action.Stop) (fun h => h.false P1Action.Stop)

end Examples.HiddenChoice
