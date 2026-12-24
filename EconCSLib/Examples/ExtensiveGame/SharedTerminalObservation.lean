/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectiveKernelBehavioralProfile

/-!
# A terminal and a live prefix may share an observation

A fair transition stops or stays live, and the information statistic reveals
neither. Every live prefix is a chance prefix, so no player moves. One
abstract law serves the single information value: it is used at the live
prefix and never queried at the terminal one. Its two half-weight atoms
realize the same concrete chance action.
-/

@[expose] public section

namespace Examples.SharedTerminalObservation

/-- The transition coin also supplies the profile's abstract action law. -/
def coin : FiniteLaw Bool where
  atoms := [(false, 1 / 2), (true, 1 / 2)]
  normalized := by decide +kernel

/-- False can loop or terminate. True has no action. -/
abbrev arena : KernelArena where
  State := Bool
  Action b := if b then Empty else Unit
  next _ _ := coin

instance (s : arena.State) : Decidable (IsEmpty (arena.Action s)) := by
  cases s
  · exact isFalse fun h => h.false ()
  · exact isTrue (inferInstanceAs (IsEmpty Empty))

/-- The unique legal move at a live state. -/
def move (s : arena.State) (live : ¬ IsEmpty (arena.Action s)) : arena.Action s := by
  cases s
  · exact ()
  · exact (live (inferInstanceAs (IsEmpty Empty))).elim

/-- Both abstract choices implement the same concrete move, and the only
information value reveals nothing. -/
abbrev presentation : arena.EffectiveKernelPresentation where
  information := { Information := fun _ => Unit, informationAt := fun _ _ => () }
  realization := {
    AbstractAction := fun _ => Bool
    realizationLaw := fun _ h live _ => FiniteLaw.pure (move h.latestState live) }
  terminalDecision _ := inferInstance
  isChance _ _ := true
  chanceLaw _ h live := FiniteLaw.pure (move h.latestState live)

/-- The same coin is supplied at every prefix, terminal or not. -/
def profile : KernelArena.EffectiveKernelBehavioralProfile presentation where
  abstractLaw? _ _ := some coin
  nonterminal_isSome _ _ _ := rfl
  chance_equivalent _ h live _ :=
    FiniteLaw.bind_pure_const_equivalent _ (move h.latestState live)

private def branch (s : Bool) : arena.EventPrefix 1 :=
  (KernelArena.EventPrefix.initial (A := arena) false).snoc (.after false () s)

/-- The two time-one prefixes are indistinguishable but differ in terminal status. -/
example :
    presentation.information.informationAt 1 (branch true) =
        presentation.information.informationAt 1 (branch false) ∧
      IsEmpty (arena.Action (branch true).latestState) ∧
      ¬ IsEmpty (arena.Action (branch false).latestState) :=
  ⟨rfl, inferInstanceAs (IsEmpty Empty), fun h => h.false ()⟩

/-- The compiled policy still stops at the terminal prefix. -/
example : profile.finiteActionLaw? 1 (branch true) = none :=
  (profile.finiteActionLaw?_eq_none_iff ..).mpr (inferInstanceAs (IsEmpty Empty))

example : (profile.finiteActionLaw? 1 (branch false)).isSome = true := by
  decide +kernel

/-- Two steps terminate with probability `1/2 + 1/4`. -/
example :
    (profile.finitePrefixLawFrom 0 (.initial false) 2).eventMass
      (fun h => h.latestState) = 3 / 4 := by
  decide +kernel

/-- The compiled concrete law keeps both atoms of the abstract coin, while the
prescribed chance law has one. -/
example :
    (profile.compiledPolicy 0 (.initial false) (by decide)).atoms.map Prod.snd = [1 / 2, 1 / 2] ∧
    (presentation.chanceLaw 0 (.initial false) (by decide)).atoms.map Prod.snd = [1] := by
  decide +kernel

end Examples.SharedTerminalObservation
