---
id: game_theory.cooperative_game.shapley_uniqueness
title: Shapley Uniqueness Theorem
kind: theorem
status: staged
primary_topic: game_theory.cooperative_game
topics:
  - game_theory.cooperative_game
  - game_theory.cooperative_game.shapley_value
uses:
  - game_theory.cooperative_game.shapley_value
  - game_theory.cooperative_game.shapley_axioms
  - game_theory.cooperative_game.shapley_value_efficient
lean:
  modules:
    - EconCSLib.GameTheory.CoalitionalGame.ShapleyValue
    - EconCSLib.GameTheory.CoalitionalGame.ShapleyUniqueness
  declarations:
    - CoalitionalGame.unanimityGame
    - CoalitionalGame.unanimityGame_isNullPlayer
    - CoalitionalGame.unanimityGame_areSymmetric
    - CoalitionalGame.payoff_unanimityGame
    - CoalitionalGame.shapleyValue_satisfiesSymmetry
    - CoalitionalGame.shapleyValue_satisfiesNullPlayer
    - CoalitionalGame.shapleyValue_satisfiesAdditivity
    - CoalitionalGame.unanimityGame_induction
    - CoalitionalGame.shapleyValue_unique
    - CoalitionalGame.shapleyValue_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - coalitional-game
  - shapley-value
  - uniqueness
---

# Shapley Uniqueness Theorem

**Theorem.** On finite real-valued transferable-utility games, a payoff
rule satisfies efficiency, symmetry, the null player property and additivity
if and only if it is the Shapley value.

## Proof Sketch

First check the axioms for the Shapley formula. Use
[[game_theory.cooperative_game.shapley_value_efficient]] for efficiency.
Swapping symmetric players bijects their predecessor coalitions, preserving
the weights and marginal contributions. A null player has zero marginal
contribution in every term. Marginal contributions add when games are added.

For uniqueness, fix a nonempty coalition $T$ and a real prize $c$. The
unanimity game pays $c$ to a coalition precisely when it contains $T$ and
zero otherwise. Players outside $T$ are null. Its members are symmetric,
so efficiency gives each member $c/|T|$. This argument works directly for
every real prize and requires no homogeneity assumption.

Process nonempty coalitions in order of increasing size. At coalition $T$,
subtract the unanimity game whose prize is the current residual worth of
$T$. This sets the worth of $T$ to zero while leaving every previously
processed coalition unchanged. Only supersets of $T$ can change. The
residual eventually vanishes everywhere, and the null player property
determines all payoffs there. Adding the games back proves uniqueness.

## Lean Status

`CoalitionalGame.unanimityGame_induction` gives the general induction
principle. `CoalitionalGame.shapleyValue_unique` proves uniqueness and
`CoalitionalGame.shapleyValue_iff` states the full characterization.

## References

- [MSZ Ch.18, Thm 18.13 and Thm 18.15] Maschler, Solan, Zamir,
  *Game Theory*.
