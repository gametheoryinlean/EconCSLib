---
id: game_theory.extensive_game.perfect_information.spe_implies_nash
title: Subgame-Perfect Equilibrium Implies Nash Equilibrium
kind: proposition
status: proved
primary_topic: game_theory.extensive_game
topics:
  - game_theory.extensive_game
  - game_theory.extensive_game.perfect_information
uses:
  - game_theory.extensive_game.perfect_information.subgame_perfect_equilibrium
lean:
  modules:
    - EconCSLib.GameTheory.ExtensiveGame.GameTreeNE
    - EconCSLib.GameTheory.ExtensiveGame.GameTreePositional
  declarations:
    - GameTree.IsSubgamePerfect.toNE
    - GameTree.IsStandardSubgamePerfect.toStandardNashEquilibrium
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - extensive-game
  - subgame-perfect-equilibrium
  - nash-equilibrium
---

# Subgame-Perfect Equilibrium Implies Nash Equilibrium

In a perfect-information game, every subgame-perfect equilibrium is a Nash
equilibrium of the whole game.

## Proof Sketch

The whole game is the subgame rooted at the origin. Since subgame perfection
requires the continuation profile to be Nash in every subgame, applying the
definition at the origin gives the Nash condition for the original game.

## Formalization scope

`GameTree.IsStandardSubgamePerfect.toStandardNashEquilibrium` states the
implication for position-indexed strategies against history-dependent
unilateral deviations, the standard reading of the definition, on finite
perfect-information trees without chance. `GameTree.IsSubgamePerfect.toNE`
states it for structural strategies, which choose by the value of the
continuation tree and are compared with structural deviations. Trees with
chance nodes are not covered.

## References

- [MFoGT, Def. 6.2.6] Laraki, Renault, and Sorin, *Mathematical Foundations of Game Theory*. SPE requires Nash equilibrium in every subgame, including the whole game at the origin.
