/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.PositionalSolver
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# First positional tree

Checked client of the opening example in `docs/design/efg-entry-points.md`.
The last maximizing child determines both the off-path reply and the root move.
-/

@[expose] public section

open GameTree

namespace FirstTree

/-- A terminal payoff pair in player order. -/
def leaf (a b : ℚ) : GameTree Bool ℚ :=
  .Leaf fun player => if player then b else a

/-- Player B is indifferent. -/
def reply : GameTree Bool ℚ := .Node true (leaf 5 4) [leaf 1 4]
/-- Player A chooses between continuing and taking three. -/
def game : GameTree Bool ℚ := .Node false reply [leaf 3 0]

example : optPositionalStrategy [0] true (leaf 5 4) [leaf 1 4] = 1 := by
  decide +kernel

example : optPositionalStrategy [] false reply [leaf 3 0] = 1 := by
  decide +kernel

example : IsStandardSubgamePerfect optPositionalStrategy game :=
  optPositionalStrategy_isStandardSubgamePerfect game

end FirstTree
