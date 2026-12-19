---
id: game_theory.extensive_game.perfect_information.subgame_perfect_equilibrium
title: Subgame-Perfect Equilibrium In Perfect-Information Games
kind: definition
status: formalized
primary_topic: game_theory.extensive_game
topics:
  - game_theory.extensive_game
  - game_theory.extensive_game.perfect_information
uses:
  - game_theory.extensive_game.core.history_and_subgame
  - game_theory.strategic_game.nash_equilibrium
lean:
  modules:
    - EconCSLib.GameTheory.ExtensiveGame.GameTreeSPE
    - EconCSLib.GameTheory.ExtensiveGame.GameTreePositional
  declarations:
    - GameTree.IsSubgamePerfect
    - GameTree.IsStandardSubgamePerfect
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
tags:
  - extensive-game
  - subgame-perfect-equilibrium
---

# Subgame-Perfect Equilibrium In Perfect-Information Games

A strategy profile $\sigma$ is subgame-perfect if for every position $p$, the
continuation strategy profile $\sigma[p]$ induced by $\sigma$ is a Nash equilibrium
of the subgame $G[p]$.

This strengthens Nash equilibrium by requiring optimality after every possible
history, including histories not reached by the equilibrium play.

## Formalization scope

`GameTree.IsStandardSubgamePerfect` is this definition for pure
position-indexed strategies: positions are index paths from the root, and
deviations may depend on the whole history. `GameTree.IsSubgamePerfect`
and `GameTree.IsSubgamePerfectOn` use structural strategies, which choose by
the value of the continuation tree, so equal continuation trees share a
choice. `GameTree.Strategy.RealizedBy.isSubgamePerfectOn_iff` shows that
`IsSubgamePerfectOn` is the standard definition read for such strategies.
Standard equilibria that choose unequal child trees at equal continuation trees
have no structural counterpart. Different indices can denote the same child.

## References

- [MFoGT, Def. 6.2.6] Laraki, Renault, and Sorin, *Mathematical Foundations of Game Theory*. A strategy profile is subgame-perfect if every continuation strategy is Nash in every subgame.
