/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Compiler.FiniteImperfectObserved
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ObservedChance
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Mixed
import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# Finite imperfect-information compilation

This example keeps the compact tiny-game data, its observed-EFG compiler, and
the perfect-recall regression outside the reusable frontend and compiler
modules.
-/

@[expose] public section

namespace Examples.ImperfectInformation

open FiniteImperfectGame

/-- The first player chooses a branch hidden from the second player. -/
inductive Player | P0 | P1
  deriving DecidableEq

/-- Both hidden branches lead to a common terminal state. -/
inductive State | root | left | right | stop
  deriving DecidableEq

instance : Fintype State :=
  ⟨⟨[State.root, State.left, State.right, State.stop], by decide⟩,
    fun x => by cases x <;> decide⟩

/-- Information shared by the two second-player decisions. -/
inductive Info | hiddenChoice
  deriving DecidableEq

/-- The first player can select either branch. -/
inductive RootAction | L | R
  deriving DecidableEq

/-- The second player can only stop. -/
inductive P1Action | Stop
  deriving DecidableEq

/-- A tiny imperfect-information game where player 1 cannot distinguish two
singleton-action states reached after player 0's root choice. -/
def tiny : FiniteImperfectGame Player ℤ where
  State := State
  InfoSet := Info
  InfoAction
    | .hiddenChoice => P1Action
  Action
    | .root => RootAction
    | .left => P1Action
    | .right => P1Action
    | .stop => PEmpty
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
  info
    | .left => some .hiddenChoice
    | .right => some .hiddenChoice
    | _ => none
  actionEquiv
    | .left, .hiddenChoice, _ => Equiv.refl P1Action
    | .right, .hiddenChoice, _ => Equiv.refl P1Action
    | .root, .hiddenChoice, h => by simp at h
    | .stop, .hiddenChoice, h => by simp at h
  payoff _ _ := 0

theorem tiny_same_mover : tiny.SameMoverOnInfo := by
  intro s t k hs ht
  cases s <;> cases t <;> cases k <;> simp [tiny] at hs ht ⊢

theorem tiny_no_chance_on_info : tiny.NoChanceOnDecisionInfo := by
  intro s k hs
  cases s <;> cases k <;> simp [tiny] at hs ⊢

/-- The two nodes in the hidden information set expose equivalent action
types. -/
theorem tiny_same_actions : tiny.SameActionsOnInfo := by
  exact tiny.sameActionsOnInfo

/-- The tiny compact game satisfies the compiler's local information
well-formedness obligations. -/
theorem tiny_infoWellFormed : tiny.InfoWellFormed :=
  ⟨tiny_same_mover,
    tiny_no_chance_on_info⟩

/-- Conservative observed-EFG compiler certificate for the tiny game. -/
theorem tinyObservedCompiler : tiny.ObservedCompiler :=
  ObservedCompiler.ofInfoWellFormed
    tiny_infoWellFormed

/-- Only the stop state has an empty action type in the tiny game. -/
local instance (s : tiny.toExtensiveGame.State) :
    Decidable (tiny.toExtensiveGame.isTerminal s) := by
  cases s
  · exact isFalse fun h => h.false RootAction.L
  · exact isFalse fun h => h.false P1Action.Stop
  · exact isFalse fun h => h.false P1Action.Stop
  · exact isTrue ⟨PEmpty.elim⟩

/-- The tiny finite imperfect game compiled to the canonical observed-EFG
interface. -/
def tinyObservedGame :
    ExtensiveGame.ObservedGame Player ℤ :=
  tinyObservedCompiler.toObservedGame

/-- Complete history reaching the left hidden node. -/
def tinyLeftHistory :
    tiny.toExtensiveGame.toArena.HistoryFrom
      tiny.toExtensiveGame.init :=
  ⟨State.left,
    (Arena.History.nil :
      tiny.toExtensiveGame.toArena.History
        tiny.toExtensiveGame.init
        tiny.toExtensiveGame.init).snoc RootAction.L⟩

/-- Complete history reaching the right hidden node. -/
def tinyRightHistory :
    tiny.toExtensiveGame.toArena.HistoryFrom
      tiny.toExtensiveGame.init :=
  ⟨State.right,
    (Arena.History.nil :
      tiny.toExtensiveGame.toArena.History
        tiny.toExtensiveGame.init
        tiny.toExtensiveGame.init).snoc RootAction.R⟩

/-- Player 1 moves at the left hidden history. -/
theorem tinyLeftHistory_mover :
    tinyObservedGame.base.mover tinyLeftHistory.1 =
      some Player.P1 := by
  rfl

/-- Player 1 moves at the right hidden history. -/
theorem tinyRightHistory_mover :
    tinyObservedGame.base.mover tinyRightHistory.1 =
      some Player.P1 := by
  rfl

/-- The left hidden history admits the `Stop` action. -/
theorem tinyLeftHistory_nonterminal :
    ¬ tinyObservedGame.base.isTerminal tinyLeftHistory.1 :=
  fun hterminal => hterminal.false P1Action.Stop

/-- The right hidden history admits the `Stop` action. -/
theorem tinyRightHistory_nonterminal :
    ¬ tinyObservedGame.base.isTerminal tinyRightHistory.1 :=
  fun hterminal => hterminal.false P1Action.Stop

theorem tinyLeftHistory_decision :
    tinyObservedGame.base.toArena.IsDecision tinyLeftHistory.1 :=
  tinyObservedGame.base.toArena.isDecision_of_not_isTerminal _
    tinyLeftHistory_nonterminal

theorem tinyRightHistory_decision :
    tinyObservedGame.base.toArena.IsDecision tinyRightHistory.1 :=
  tinyObservedGame.base.toArena.isDecision_of_not_isTerminal _
    tinyRightHistory_nonterminal

/-- The compiler actually identifies the left and right player-1 decisions as
one information state. -/
theorem tinyObserved_infoAt_left_right :
    tinyObservedGame.infoAt
        tinyLeftHistory Player.P1 tinyLeftHistory_mover
          tinyLeftHistory_decision =
      tinyObservedGame.infoAt
        tinyRightHistory Player.P1 tinyRightHistory_mover
          tinyRightHistory_decision :=
  tiny.decisionInfoAt_eq_of_same_info
    State.left State.right Player.P1
    tinyLeftHistory_mover tinyRightHistory_mover
    Info.hiddenChoice rfl rfl

/-- Consequently every compiled pure profile makes the same packaged abstract
choice at the two hidden nodes. -/
theorem tinyObserved_choice_left_right
    (profile : tinyObservedGame.PureProfile) :
    (⟨tinyObservedGame.representedInfoAt
          tinyLeftHistory Player.P1 tinyLeftHistory_mover
            tinyLeftHistory_decision,
        profile Player.P1
          (tinyObservedGame.representedInfoAt
            tinyLeftHistory Player.P1 tinyLeftHistory_mover
              tinyLeftHistory_decision)⟩ :
      Σ information : tinyObservedGame.RepresentedInfo Player.P1,
        tinyObservedGame.InfoAction Player.P1 information.1) =
    ⟨tinyObservedGame.representedInfoAt
        tinyRightHistory Player.P1 tinyRightHistory_mover
          tinyRightHistory_decision,
      profile Player.P1
        (tinyObservedGame.representedInfoAt
          tinyRightHistory Player.P1 tinyRightHistory_mover
            tinyRightHistory_decision)⟩ :=
  profile.choice_eq_of_infoState_eq
    tinyObservedGame Player.P1
    tinyLeftHistory tinyRightHistory
    tinyLeftHistory_mover tinyRightHistory_mover
    tinyLeftHistory_decision tinyRightHistory_decision
    tinyObserved_infoAt_left_right

/-- Remaining decision depth of a compact tiny-game state. -/
def tinyDecisionRank : State → ℕ
  | .root => 2
  | .left | .right => 1
  | .stop => 0

/-- Every tiny-game action consumes exactly one unit of decision depth. -/
theorem tinyDecisionRank_next
    (state : State) (action : tiny.Action state) :
    tinyDecisionRank (tiny.next state action) + 1 =
      tinyDecisionRank state := by
  cases state <;> cases action <;> rfl

/-- A complete tiny-game history partitions the initial decision depth into
elapsed actions and remaining depth. -/
theorem tinyHistory_length_add_rank
    {state : State}
    (path :
      tiny.toExtensiveGame.toArena.History
        tiny.toExtensiveGame.init state) :
    path.length + tinyDecisionRank state = 2 := by
  refine
    Arena.History.rec
      (motive := fun state path =>
        path.length + tinyDecisionRank state = 2)
      ?_ ?_ path
  · rfl
  · intro state path action ih
    rw [Arena.History.length_snoc]
    change
      (path.length + 1) +
          tinyDecisionRank (tiny.next state action) =
        2
    have hstep := tinyDecisionRank_next state action
    omega

/-- A player-controlled tiny-game state has positive remaining decision
depth. -/
theorem tinyDecisionRank_pos_of_mover
    {state : State} {i : Player}
    (hmover : tiny.mover state = some i) :
    0 < tinyDecisionRank state := by
  cases state <;> cases i <;> simp [tiny, tinyDecisionRank] at hmover ⊢

/-- Every decision in the tiny game is the acting player's first decision. -/
theorem tinyObserved_ownDecisionHistory_eq_nil
    (i : Player)
    (history :
      tinyObservedGame.base.toArena.HistoryFrom
        tinyObservedGame.base.init)
    (hmover :
      tinyObservedGame.base.mover history.1 = some i) :
    tinyObservedGame.ownDecisionHistory i history = [] := by
  obtain ⟨state, path⟩ := history
  have hlength := tinyHistory_length_add_rank path
  have hrank :
      0 < tinyDecisionRank state := by
    apply tinyDecisionRank_pos_of_mover
    exact hmover
  cases path with
  | nil =>
      rfl
  | @snoc previous path action =>
      cases path with
      | nil =>
          cases action <;> cases i <;>
            simp [ExtensiveGame.ObservedGame.ownDecisionHistory,
              ExtensiveGame.ControlledObservedGame.ownDecisionHistory,
              ExtensiveGame.ControlledObservedGame.ownDecisionHistoryPath,
              tinyObservedGame,
              FiniteImperfectGame.ObservedCompiler.toObservedGame,
              FiniteImperfectGame.toExtensiveGame, tiny] at hmover ⊢
      | @snoc earlier earlierPath earlierAction =>
          simp [Arena.History.length] at hlength
          omega

/-- A factorization certificate for perfect recall in the compiled tiny
imperfect-information game. -/
def tinyObservedRecallCertificate :
    tinyObservedGame.RecallCertificate where
  remembered := fun _ _ => []
  remembered_infoAt := by
    intro i history hmover _hnonterminal
    exact
      (tinyObserved_ownDecisionHistory_eq_nil
        i history hmover).symm

/-- The compiled tiny imperfect-information game has perfect recall even
though player 1's current information state merges two distinct histories. -/
theorem tinyObserved_perfectRecall :
    tinyObservedGame.PerfectRecall :=
  tinyObservedRecallCertificate.perfectRecall

end Examples.ImperfectInformation

/-! ## A hidden repeated visit behind an asymmetric chance gate

The gate opens with probability `1/3`. To win, the player must enter and then
exit at the same information set. Abstract `false` realizes concrete `true`.
Both terminal states retain stale player labels and no information label.
-/

namespace Examples.ImperfectInformation.Gate

open ExtensiveGame.ObservedChanceGame

/-- The chance gate, two visits to one information set, and the two outcomes. -/
inductive Stage | toss | first | second | win | lose
  deriving DecidableEq

/-- Enumerate all five stages of the gate game. -/
local instance : Fintype Stage :=
  ⟨⟨[Stage.toss, Stage.first, Stage.second, Stage.win, Stage.lose], by decide⟩,
    fun x => by cases x <;> decide⟩

/-- Realize each abstract action by its Boolean complement. -/
def flip : Bool ≃ Bool :=
  ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩

/-- To win, choose abstract `false` on the first visit and `true` on the second. -/
def source : FiniteImperfectGame Unit Bool where
  State := Stage
  InfoSet := Unit
  InfoAction _ := Bool
  Action
    | .win | .lose => Empty
    | _ => Bool
  next
    | .toss, b => if b then .first else .lose
    | .first, b => if b then .second else .lose
    | .second, b => if b then .lose else .win
  init := .toss
  mover
    | .toss => none
    | _ => some ()
  info
    | .first | .second => some ()
    | _ => none
  actionEquiv
    | .first, _, _ => flip
    | .second, _, _ => flip
    | .toss, _, h | .win, _, h | .lose, _, h => by cases h
  payoff s _ := s == .win

/-- Both outcomes have empty action types despite retaining a player label. -/
local instance terminal (s : source.toExtensiveGame.State) :
    Decidable (source.toExtensiveGame.isTerminal s) := by
  cases s
  · exact isFalse fun h => h.false true
  · exact isFalse fun h => h.false true
  · exact isFalse fun h => h.false true
  · exact isTrue ⟨Empty.elim⟩
  · exact isTrue ⟨Empty.elim⟩

/-- Compile the shared information set with probability `1/3` of passing the initial gate. -/
def compiler : source.ObservedChanceCompiler where
  infoWellFormed := by
    constructor
    · intro x y k hx hy
      cases x <;> cases y <;> simp [source] at hx hy ⊢
    · intro x k hx
      cases x <;> simp [source] at hx ⊢
  chanceLaw := by
    intro s h
    cases s
    · exact ⟨[(true, 1 / 3), (false, 2 / 3)], by norm_num⟩
    all_goals cases h.1

/-- The observed chance game obtained from the compact presentation. -/
abbrev game := compiler.toObservedChanceGame

/-- Complete histories beginning at the initial chance move. -/
abbrev History := game.observed.base.toArena.HistoryFrom game.observed.base.init

/-- The empty history before the gate opens or closes. -/
def root : History := ⟨Stage.toss, Arena.History.nil⟩

/-- The losing history where the gate closes immediately. -/
def lost : History := ⟨Stage.lose, root.2.snoc false⟩

/-- The winning history passes the gate and takes concrete actions `true` then `false`. -/
def won : History := ⟨Stage.win, ((root.2.snoc true).snoc true).snoc false⟩

example : game.observed.observe () lost = none := rfl
example : game.observed.observe () won = none := rfl

/-- A pure plan that chooses the same abstract action on both visits. -/
def plan (b : Bool) : game.observed.PureStrategy () := by
  intro coordinate
  have live := game.observed.representedInfo_nonempty_infoAction () coordinate
  obtain ⟨label, _⟩ := coordinate
  cases label with
  | inl => exact b
  | inr singleton =>
    obtain ⟨s, _⟩ := singleton
    cases s
    · exact b
    · exact b
    · exact b
    · exact (not_nonempty_iff.mpr (inferInstanceAs (IsEmpty Empty)) live).elim
    · exact (not_nonempty_iff.mpr (inferInstanceAs (IsEmpty Empty)) live).elim

/-- The uniform law on the two abstract actions. -/
def fair : FiniteLaw Bool := ⟨[(false, 1 / 2), (true, 1 / 2)], by norm_num⟩

/-- The behavioral profile draws a fresh fair action at each visit. -/
def behavioral : game.observed.BehavioralProfile :=
  fun _ information => fair.map fun b => plan b information

/-- The mixed profile draws one pure plan for the entire play. -/
def mixed : game.observed.MixedProfile := fun _ => fair.map plan

/-- The law of event prefixes after the given number of behavioral steps. -/
def prefixes (steps : ℕ) :=
  BehavioralProfile.finitePrefixLawFrom (G := game) terminal behavioral 0
    (KernelArena.EventPrefix.initial (A := game.finiteHistoryArena) root) steps

/-- The marginal law of the latest history in a behavioral prefix. -/
def latest (steps : ℕ) := (prefixes steps).map fun pre => pre.latestState

/-- The Boolean payoff records whether the history ends at the winning stage. -/
def isWin (h : History) := game.observed.base.payoff h.1 ()

example : (latest 1).eventMass (fun h => Stage.first == h.1) = 1 / 3 := by decide +kernel
example : (latest 2).eventMass (fun h => Stage.second == h.1) = 1 / 6 := by decide +kernel
example : (latest 3).eventMass isWin = 1 / 12 := by decide +kernel

-- The event clock advances even when the last legal action has already occurred.
example : latest 4 = latest 3 := by
  apply FiniteLaw.ext
  rfl'

/-- Reuse the compact terminal test in the compiled history executor. -/
local instance (s : game.observed.base.State) : Decidable (game.observed.base.isTerminal s) :=
  terminal s

example : latest 3 = game.observed.base.toArena.stochasticHistoryLawFrom
    (BehavioralProfile.toHistoryPolicy game behavioral) root 3 := by
  apply FiniteLaw.ext
  rfl'

-- A mixed plan commits to the same action at both visits, preventing a win.
example : (game.mixedStoppedPayoffLawFrom mixed root 3).eventMass
    (fun payoff => payoff.any (· ())) = 0 := by
  let run := fun p : game.observed.PureProfile =>
    game.behavioralStoppedPayoffLawFrom (p.toBehavioral game.observed) root 3
  have marginal := FiniteLaw.fintypePi_map_apply mixed ()
  have joint : (mixed.pureProfileLaw game.observed).Equivalent
      ((mixed ()).map fun s _ => s) := by
    have h := marginal.map (fun s (_ : Unit) => s)
    have recover : ((fun s (_ : Unit) => s) ∘
        (fun outcome : game.observed.PureProfile => outcome ())) = id := by
      funext p i
      cases i
      rfl
    rw [FiniteLaw.map_comp, recover, FiniteLaw.map_id] at h
    exact h
  have dist := joint.bind (leftNext := run) (rightNext := run)
    (fun _ => FiniteLaw.Equivalent.refl _)
  refine (dist.eventMass (fun payoff => payoff.any (· ()))).trans ?_
  decide +kernel

end Examples.ImperfectInformation.Gate
