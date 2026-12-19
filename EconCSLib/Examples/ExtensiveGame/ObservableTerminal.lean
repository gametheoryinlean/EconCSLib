/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectiveKernelBehavioralProfile

/-!
# Terminal status must be observable

A fair transition can stop or stay live. A shared observation at time one
rules out every profile. Revealing just the terminal bit admits a profile
whose two half-weight atoms realize the same concrete chance action.
-/

@[expose] public section

namespace Examples.ObservableTerminal

/-- The optional action law forces terminal status to agree on each information class. -/
theorem terminal_iff_of_same_information {A : KernelArena}
    {p : A.EffectiveKernelPresentation} (profile : KernelArena.EffectiveKernelBehavioralProfile p)
    {t : ℕ} {x y : A.EventPrefix t}
    (h : p.information.informationAt t x = p.information.informationAt t y) :
    IsEmpty (A.Action x.latestState) ↔ IsEmpty (A.Action y.latestState) := by
  have iff_none (z : A.EventPrefix t) :
      IsEmpty (A.Action z.latestState) ↔
        profile.abstractLaw? t (p.information.informationAt t z) = none := by
    refine ⟨profile.terminal_none t z, fun hz => ?_⟩
    by_contra live
    simpa [hz] using profile.nonterminal_isSome t z live
  rw [iff_none x, iff_none y, h]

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

/-- Both abstract choices implement the same concrete move. -/
abbrev presentation (info : arena.EventInformation) :
    arena.EffectiveKernelPresentation where
  information := info
  realization := {
    AbstractAction := fun _ => Bool
    realizationLaw := fun _ h live _ => FiniteLaw.pure (move h.latestState live) }
  terminalDecision _ := inferInstance
  isChance _ _ := true
  chanceLaw _ h live := FiniteLaw.pure (move h.latestState live)

private abbrev blind := presentation
  { Information := fun _ => Unit, informationAt := fun _ _ => () }

private def branch (s : Bool) : arena.EventPrefix 1 :=
  (KernelArena.EventPrefix.initial (A := arena) false).snoc (.after false () s)

example : IsEmpty (KernelArena.EffectiveKernelBehavioralProfile blind) := by
  refine ⟨fun profile => ?_⟩
  have h := terminal_iff_of_same_information profile (x := branch true) (y := branch false) rfl
  exact (h.mp (inferInstanceAs (IsEmpty Empty))).false ()

/-- The terminal bit separates prefixes where a move is required from those where it is illegal. -/
abbrev visible := presentation
  { Information := fun _ => Bool
    informationAt := fun _ h => decide (IsEmpty (arena.Action h.latestState)) }

private def profile : KernelArena.EffectiveKernelBehavioralProfile visible where
  abstractLaw? _ b := if b then none else some coin
  terminal_none := by
    intro t h ht
    simp [visible, presentation, ht]
  nonterminal_isSome := by
    intro t h live
    simp [visible, presentation, live]
  chance_equivalent := by
    intro t h live _
    exact FiniteLaw.bind_pure_const_equivalent _ (move h.latestState live)

example :
    (profile.compiledPolicy 0 (.initial false) (by decide)).atoms.map Prod.snd = [1 / 2, 1 / 2] ∧
    (visible.chanceLaw 0 (.initial false) (by decide)).atoms.map Prod.snd = [1] := by
  decide +kernel

end Examples.ObservableTerminal
