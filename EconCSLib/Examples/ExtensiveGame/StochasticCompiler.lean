/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Compiler.StochasticGameTreeObserved

/-!
# Fuel at a stochastic leaf

A single fair coin transition reaches a leaf. Both evaluators give player zero
one half when the source budget includes a second unit to read that leaf.
An already terminal initial tree isolates the same offset at zero transitions.
-/

namespace Examples.StochasticCompiler

open StochasticGameTree

/-- Player zero’s payoff at the endpoint of the compiled head policy. -/
@[expose] public def compiled (tree : StochasticGameTree (Fin 2) ℚ) (steps : ℕ) : ℚ :=
  ((toExtensiveGame tree).toArena.stochasticHistoryLawFrom
    (ExtensiveGame.ObservedChanceGame.BehavioralProfile.toHistoryPolicy
      (toObservedChanceGame tree) (policyToBehavioralProfile tree headPolicy))
    ⟨tree, Arena.History.nil⟩ steps).expectRat
      (fun history => (toExtensiveGame tree).payoff history.1 0)

example (tree : StochasticGameTree (Fin 2) ℚ) (steps : ℕ) :
    compiled tree steps = expectedPayoffAtFuel (steps + 1) headPolicy tree 0 :=
  stochasticHistoryLawFrom_expect_payoff tree headPolicy ⟨tree, Arena.History.nil⟩ steps 0

example : compiled (.Leaf fun _ => 1) 0 = 1 ∧
    expectedPayoffAtFuel 0 (headPolicy : Policy (Fin 2) ℚ) (.Leaf fun _ => 1) 0 = 0 := by
  decide +kernel

example : compiled fairCoinGame 0 = 0 ∧ compiled fairCoinGame 1 = 1 / 2 ∧
    expectedPayoffAtFuel 1 (headPolicy : Policy (Fin 2) ℚ) fairCoinGame 0 = 0 ∧
    expectedPayoffAtFuel 2 (headPolicy : Policy (Fin 2) ℚ) fairCoinGame 0 = 1 / 2 := by
  decide +kernel

example (tree : StochasticGameTree (Fin 2) ℚ)
    (s : (toObservedChanceGame tree).observed.base.State) :
    Decidable ((toObservedChanceGame tree).observed.base.isTerminal s) := inferInstance

end Examples.StochasticCompiler
