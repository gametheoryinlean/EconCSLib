/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Objective
public import EconCSLib.GameTheory.ExtensiveGame.Winning.Determinacy
public import EconCSLib.GameTheory.ExtensiveGame.Winning.DeterminacyCompat

/-!
# Logical winning and two-player determinacy

Extends `Interface.Objective` with backward induction and its payoff-aware
adapters. For perfect information without chance, the controlled
`WellFoundedTwoPlayerHypotheses.isTwoPlayerDetermined` theorem requires
backward-induction data. The finite result also supplies a well-founded
case. Neither result asserts determinacy for arbitrary infinite play.
-/
