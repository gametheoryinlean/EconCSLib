/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSGContinuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Repeated simultaneous bits with random stopping

Two players submit bits simultaneously. With probability one half they play
again. Otherwise the game stops and player zero wins on a match. While the
game runs, a player sees just the number of completed rounds. We exhibit a
serialized decision for each player at every round and invert behavioral
strategy restriction, even though player one moves after player zero.
Adding a redundant Boolean tag that is always false at decisions destroys
injectivity of restriction. We exhibit two distinct strategies with the same
compiled image. Thus the padded model admits no compatible strategy equivalence.
Both models transfer Nash at initialization and all macro roots. In
`padded_macroNash_iff`, the incumbent profile supplies choices on unused
tags. Classical choice supplies fallback actions only inside the proofs.
`matching_macro_reward` works for any supplied fallback data.
-/

@[expose] public section

open ExtensiveGame ExtensiveGame.FOSG.Sequentialization

namespace Examples.SimultaneousBits

/-- The live world is `none`. A terminal world records the winner. -/
abbrev coins : FOSG (Fin 2) ℕ where
  WorldState := Option (Fin 2)
  PlayerAction _ world := match world with
    | none => Bool
    | some _ => Empty
  init := FiniteLaw.pure none
  transition
    | none, bits =>
      { atoms := [(none, 1 / 2), (some (if bits 0 = bits 1 then 0 else 1), 1 / 2)]
        normalized := by norm_num }
    | some _, bits => nomatch bits 0
  Observation := fun _ => Unit
  PublicObservation := Unit
  observe := fun _ _ _ _ => ()
  publicObserve := fun _ _ _ => ()
  publicOf := fun _ _ => ()
  observe_public := fun _ _ _ _ => rfl
  isTerminal world := world.isSome
  terminal_iff := by
    intro world
    cases world with
    | none => exact ⟨by simp, fun h => (h.false (fun _ => false)).elim⟩
    | some => exact ⟨fun _ => ⟨fun bits => nomatch bits 0⟩, fun _ => rfl⟩
  payoff world i := if world = some i then 1 else 0

/-- Decide whether the winner has been recorded. -/
instance (world : coins.WorldState) : Decidable (coins.isTerminal world) :=
  inferInstanceAs (Decidable (world.isSome = true))

/-- A player's information consists of one unit signal for each previous round. -/
abbrev model : coins.DecisionModel where
  InfoState := fun _ => List Unit
  infoAt h _ i := coins.privateObservations i h.2
  infoObserve _ := id
  infoAt_observe _ _ _ := rfl
  InfoAction _ _ := Bool
  actionEquiv := by
    rintro ⟨world, _⟩ h _
    cases world with
    | none => exact Equiv.refl _
    | some => exact (h rfl).elim

/-- The observed game after serializing the two hidden choices. -/
abbrev target := (observedChanceGameCore coins model (fun _ => 0)).observed

-- Following any number of restarts gives a genuine player-zero history.
private theorem reaches (i : Fin 2) (signals : List Unit) :
    ∃ path : coins.History none,
      coins.privateObservations i path = signals ∧
      Nonempty (target.base.toArena.History target.base.init
        (boundary coins ⟨none, path⟩)) := by
  induction signals using List.reverseRecOn with
  | nil =>
    refine ⟨FOSG.History.initial (G := coins) none, rfl, ⟨(Arena.History.nil :
      target.base.toArena.History target.base.init target.base.init).snoc none⟩⟩
  | append_singleton signals u ih =>
    obtain ⟨path, hs, ⟨serialized⟩⟩ := ih
    refine ⟨.snoc path _ none, ?_, ⟨((serialized.snoc false).snoc false).snoc none⟩⟩
    rw [FOSG.privateObservations, hs]

/-- Both players have a genuine serialized decision at every signal history. -/
theorem represented : target.AllDecisionInfoRepresented := by
  intro i signals
  obtain ⟨path, hs, ⟨serialized⟩⟩ := reaches i signals
  fin_cases i
  · exact ⟨⟨⟨_, serialized⟩, rfl, ⟨false⟩, hs⟩⟩
  · exact ⟨⟨⟨_, serialized.snoc true⟩, rfl, ⟨false⟩, hs⟩⟩

/-- Restriction to actual serialized decisions preserves all behavioral choices. -/
def strategyEquivalence :
    BehavioralStrategyEquivalence coins model (fun _ => 0) (fun _ => True) :=
  .ofAllDecisionInfoRepresented coins model _ _ represented

/-- Expected reward gives zero to a round that has not yet terminated at the horizon. -/
def utility (law : (Option (Fin 2 → ℕ) → ℚ) → ℚ) (i : Fin 2) : ℚ :=
  law fun outcome => (outcome.elim 0 fun reward => reward i : ℕ)

example : model.RespectsMemory (M := fun _ => Unit) (fun _ _ => ()) :=
  fun _ _ _ _ _ h _ => h

/-- Matching constant actions give player zero the terminal reward. -/
def matching : model.BehavioralProfile := fun _ _ => FiniteLaw.pure false

example : utility ((sourceBehavioralGameForm coins model 0).outcome matching) 0 = 0 := by
  decide +kernel

example : utility ((sourceBehavioralGameForm coins model 1).outcome matching) 0 = 1/2 := by
  decide +kernel

example : utility ((sourceBehavioralGameForm coins model 2).outcome matching) 0 = 3/4 := by
  decide +kernel

example : utility ((serializedBehavioralGameForm coins model (fun _ => 0)
    (fun _ => True) 2).outcome
    (serializedObservedBehavioralProfile coins model (fun _ => 0) (fun _ => True) matching)) 0 =
    3/4 := by
  decide +kernel

/-- The compiled macro controller also gives player zero reward `3/4` after
two rounds, independently of the auxiliary fallback choices. -/
theorem matching_macro_reward
    (data : MacroPolicyData coins model (fun _ => 0) (fun _ => True)) :
    ((initializedTargetStateLaw coins model (fun _ => 0) (fun _ => True)
      data (model.behavioralHistoryPolicy matching) 2).map
        (serializedStoppedPayoffAtHistory coins (fun _ => 0))).expectRat
          (fun outcome => (outcome.elim 0 fun reward => reward 0 : ℕ)) = 3 / 4 := by
  have eq := initializedPayoffLaw_eq coins model (fun _ => 0) (fun _ => True)
    data (model.behavioralHistoryPolicy matching) 2
  rw [← FiniteLaw.equivalent_iff_expectRat.mp eq]
  decide +kernel

private theorem hasMacroData (D : coins.DecisionModel) :
    Nonempty (MacroPolicyData coins D (fun _ => 0) (fun _ => True)) := by
  classical
  exact ⟨{ micro :=
            { policy := fun _ h => Classical.choice (not_isEmpty_iff.mp h)
              historyDecidableEq := Classical.typeDecidableEq _ }
           fallback := fun _ h => FiniteLaw.pure (Classical.choice (not_isEmpty_iff.mp h)) }⟩

/-- At every finite horizon and for every profile, serialization preserves Nash
at initialization and every source history. Fallbacks are used only in the
proof of the transfer and need no executable search over arbitrary histories. -/
theorem macroNash_iff (profile : model.BehavioralProfile) (horizon : ℕ) :
    IsSourceBehavioralMacroNashOnDeclaredContinuations
        coins model (fun _ => True) utility profile horizon ↔
      IsSerializedBehavioralMacroNashOnDeclaredContinuations
        coins model (fun _ => 0) (fun _ => True) utility
        (serializedObservedBehavioralProfile coins model
          (fun _ => 0) (fun _ => True) profile) horizon := by
  obtain ⟨data⟩ := hasMacroData model
  exact behavioralMacroNashOnDeclaredContinuations_iff coins model _ _ data
    strategyEquivalence utility profile horizon

/-- An unused tag doubles the information space without changing legal moves. -/
abbrev padded : coins.DecisionModel where
  InfoState := fun _ => List Unit × Bool
  infoObserve _ x := x.1
  infoAt h ht i := (model.infoAt h ht i, false)
  infoAt_observe _ _ _ := rfl
  InfoAction _ _ := Bool
  actionEquiv := model.actionEquiv

private theorem tag_false (s : State coins) (i : Fin 2) (hm : mover coins s = some i) :
    (infoAt coins padded s i hm).2 = false := by
  cases s with
  | root | terminal | chance => simp [mover] at hm
  | player _ _ count hc _ =>
    have hi := Option.some.inj hm
    subst i
    rfl

/-- Two strategies differing only at the unused tag compile to the same strategy. -/
theorem padded_not_injective (i : Fin 2) :
    ¬ Function.Injective (serializedObservedBehavioralStrategy coins padded
      (fun _ => 0) (fun _ => True) i) := by
  intro hinj
  let constant : padded.BehavioralStrategy i := fun _ => FiniteLaw.pure false
  let tagged : padded.BehavioralStrategy i := fun info => FiniteLaw.pure info.2
  have heq : constant = tagged := by
    apply hinj
    funext information
    obtain ⟨info, ⟨w⟩⟩ := information
    change FiniteLaw.pure false = FiniteLaw.pure info.2
    exact congrArg FiniteLaw.pure
      ((congrArg Prod.snd w.infoAt_eq).symm.trans (tag_false w.history.1 i w.mover)).symm
  have := congrArg (fun strategy : padded.BehavioralStrategy i =>
    (strategy ([], true)).atoms) heq
  simp [constant, tagged, FiniteLaw.pure] at this

/-- No equivalence can have the specified restriction as its forward map. -/
theorem padded_no_equivalence :
    ¬ Nonempty (BehavioralStrategyEquivalence coins padded (fun _ => 0) (fun _ => True)) := by
  rintro ⟨certificate⟩
  apply padded_not_injective 0
  intro first second h
  apply (certificate.strategyEquiv 0).injective
  funext info
  rw [certificate.strategyEquiv_apply, certificate.strategyEquiv_apply]
  exact congrFun h info

/-- Padded strategies can differ on the unused tag. Restriction still
covers every deviation needed for Nash transfer at every macro root. -/
theorem padded_macroNash_iff (profile : padded.BehavioralProfile) (horizon : ℕ) :
    IsSourceBehavioralMacroNashOnDeclaredContinuations
        coins padded (fun _ => True) utility profile horizon ↔
      IsSerializedBehavioralMacroNashOnDeclaredContinuations
        coins padded (fun _ => 0) (fun _ => True) utility
        (serializedObservedBehavioralProfile coins padded
          (fun _ => 0) (fun _ => True) profile) horizon := by
  obtain ⟨data⟩ := hasMacroData padded
  exact behavioralMacroNashOnDeclaredContinuations_iff_of_profile
    coins padded _ _ data utility profile horizon

end Examples.SimultaneousBits
