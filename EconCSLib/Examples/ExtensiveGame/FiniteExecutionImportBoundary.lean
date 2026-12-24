/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

meta import Lean
public import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite

/-!
# Finite-law execution import boundary

The finite entry provides histories, finite kernels, conditioning and
truncation. Observed chance and controlled execution have separate imports.
-/

example := @Arena.stochasticHistoryLawFrom
example := @Arena.StochasticHistoryPolicy.searchTruncation_sound
example := @FiniteConditionalContinuation.expectRat
example := @KernelArena

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `Arena.pathLaw,
      `MeasurableKernelArena,
      `ProbabilityTheory.Kernel,
      `ExtensiveGame.ObservedChanceGame.withChanceKernel,
      `ExtensiveGame.DiscreteControlledObservedChanceGame,
      `ExtensiveGame.ObservedGame,
      `ExtensiveGame.ControlledObservedGame] do
    if env.contains name then
      throwError "Unexpected import of {name}"

@[expose] public section

namespace Examples.ExtensiveGame.FiniteExecutionImportBoundary.TerminalRealization

/-- The single action at false leads to a terminal state at true. -/
abbrev arena : KernelArena where
  State := Bool
  Action b := if b then Empty else Unit
  next _ _ := FiniteLaw.pure true

/-- Select the sole move at an active prefix. -/
def move (b : Bool) (h : ¬ IsEmpty (arena.Action b)) : arena.Action b := by
  cases b
  · exact ()
  · exact False.elim (h (inferInstanceAs (IsEmpty Empty)))

/-- Only the live state has an action law. -/
abbrev presentation : arena.EffectiveKernelPresentation where
  information := { Information := fun _ => Bool, informationAt := fun _ h => h.latestState }
  realization := {
    AbstractAction := fun _ => Unit
    realizationLaw := fun _ h live _ => FiniteLaw.pure (move h.latestState live) }
  terminalDecision := fun b => by
    cases b
    · exact isFalse fun h => h.false ()
    · exact isTrue (inferInstanceAs (IsEmpty Empty))
  isChance := fun _ _ => true
  chanceLaw := fun _ h live => FiniteLaw.pure (move h.latestState live)

/-- The abstract strategy is killed on observing the terminal state. -/
def profile : KernelArena.EffectiveKernelBehavioralProfile presentation where
  abstractLaw? := fun _ b => if b then none else some (FiniteLaw.pure ())
  terminal_none := by
    intro _ h empty
    change (if h.latestState then _ else _) = _
    split
    · rfl
    · rename_i hn
      exact (empty.false (by
        change if h.latestState then Empty else Unit
        rw [ite_eq_right hn]
        exact ())).elim
  nonterminal_isSome := by
    intro _ h live
    change (if h.latestState then none else some (FiniteLaw.pure ())).isSome = true
    split
    · rename_i ht
      exact (live (by
        change IsEmpty (if h.latestState then Empty else Unit)
        rw [ite_eq_left ht]
        infer_instance)).elim
    · rfl
  chance_equivalent := by
    intro t h live _
    have heq : h.latestState ≠ true := by
      intro ht
      apply live
      change IsEmpty (if h.latestState then Empty else Unit)
      rw [ite_eq_left ht]
      infer_instance
    apply FiniteLaw.Equivalent.of_eq
    simp [presentation, heq, FiniteLaw.pure_bind]

example : profile.finiteActionLaw? 0 (.initial true) = none := by
  apply (profile.finiteActionLaw?_eq_none_iff ..).mpr
  exact inferInstanceAs (IsEmpty Empty)

example : (profile.finiteActionLaw? 0 (.initial false)).isSome = true := by
  decide +kernel

end Examples.ExtensiveGame.FiniteExecutionImportBoundary.TerminalRealization
