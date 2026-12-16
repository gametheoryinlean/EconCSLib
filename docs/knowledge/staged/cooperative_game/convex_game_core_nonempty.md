---
id: game_theory.cooperative_game.convex_game_core_nonempty
title: Convex Games Have Nonempty Core
kind: theorem
status: staged
primary_topic: game_theory.cooperative_game
topics:
  - game_theory.cooperative_game
  - game_theory.cooperative_game.classes
uses:
  - game_theory.cooperative_game.convex_game
  - game_theory.cooperative_game.shapley_in_core_convex
lean:
  modules:
    - EconCSLib.GameTheory.CoalitionalGame.ShapleyValue
  declarations:
    - CoalitionalGame.core_nonempty_of_isConvex
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - coalitional-game
  - convex-game
  - core
---

# Convex Games Have Nonempty Core

**Theorem.** If a finite TU game is convex, then its core is nonempty.

## Proof Sketch

The [[game_theory.cooperative_game.shapley_in_core_convex]] theorem
provides a witness for core membership, namely the Shapley payoff vector.

## Lean Status

Proved by `CoalitionalGame.core_nonempty_of_isConvex`. The alternative
balancedness argument via [[game_theory.cooperative_game.bondareva_shapley]]
remains separate.

## References

- [MSZ Ch.17, Thm 17.55] Maschler, Solan, Zamir, *Game Theory*.
