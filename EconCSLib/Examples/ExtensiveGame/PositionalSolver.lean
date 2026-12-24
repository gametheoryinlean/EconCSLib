/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.PositionalSolver
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Regression tests for positional backward induction

Check the index of a maximizing child, including tied and repeated children,
and use the solver's subgame-perfection certificate on a two-player game.
-/

@[expose] public section

namespace PositionalSolverTest

open GameTree

/-- Payoffs for the two players at a leaf. -/
def leaf (x y : ℚ) : GameTree Bool ℚ :=
  .Leaf fun player => if player then y else x

-- A singleton has only index zero.
example : optPositionalStrategy [] false (leaf 1 0) [] = 0 := by decide +kernel

-- Equal children occupy distinct positions. A lower final child cannot win.
example : optPositionalStrategy [1] true (leaf 0 3) [leaf 0 3, leaf 8 1] = 1 := by
  decide +kernel

-- Only the mover ties. The choice changes the other player's payoff.
private def continuation : GameTree Bool ℚ :=
  .Node true (leaf 5 4) [leaf 7 2, leaf 1 4]

example : optPositionalStrategy [0] true (leaf 5 4) [leaf 7 2, leaf 1 4] = 2 := by
  decide +kernel

-- Anticipating the tie rule, player false prefers the outside option of 3.
private def game : GameTree Bool ℚ := .Node false continuation [leaf 3 0]

example : optPositionalStrategy [] false continuation [leaf 3 0] = 1 := by decide +kernel

example : positionalOutcome optPositionalStrategy [] game false = 3 := by
  rw [positionalOutcome_optPositionalStrategy_eq_value]
  decide +kernel

example : (optStrategy : Strategy Bool ℚ).RealizedBy optPositionalStrategy :=
  optStrategy_realizedBy_optPositionalStrategy

example (h : GameTree Bool ℚ) (t : List (GameTree Bool ℚ)) (j : Fin (h :: t).length)
    (hj : ∀ i, value ((h :: t).get i) true ≤ value ((h :: t).get j) true) :
    j ≤ optPositionalStrategy [] true h t :=
  (optPositionalStrategy_isGreatest [] true h t).2 hj

example : IsStandardSubgamePerfect optPositionalStrategy game :=
  optPositionalStrategy_isStandardSubgamePerfect game

example : IsStandardNashEquilibrium optPositionalStrategy game :=
  (optPositionalStrategy_isStandardSubgamePerfect game).toStandardNashEquilibrium

end PositionalSolverTest
