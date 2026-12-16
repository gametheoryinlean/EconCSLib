---
id: game_theory.cooperative_game.shapley_in_core_convex
title: Shapley Value Lies In The Core Of A Convex Game
kind: theorem
status: staged
primary_topic: game_theory.cooperative_game
topics:
  - game_theory.cooperative_game
  - game_theory.cooperative_game.shapley_value
uses:
  - game_theory.cooperative_game.shapley_value
  - game_theory.cooperative_game.shapley_value_efficient
  - game_theory.cooperative_game.convex_game
  - game_theory.cooperative_game.core
lean:
  modules:
    - EconCSLib.GameTheory.CoalitionalGame.ShapleyValue
  declarations:
    - CoalitionalGame.marginalContrib_mono_of_isConvex
    - CoalitionalGame.shapleyValue_mem_core_of_isConvex
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - coalitional-game
  - shapley-value
  - convex-game
  - core
---

# Shapley Value Lies In The Core Of A Convex Game

**Theorem.** If a finite TU game is convex, then its Shapley value belongs to the
core.

## Proof Sketch

Fix a coalition $T$. Keep the same player set and define $w(S)=v(S\cap T)$.
Players outside $T$ contribute zero in $w$. By
[[game_theory.cooperative_game.shapley_value_efficient]], the Shapley
payoffs in $w$ therefore sum to $v(T)$ over the players in $T$.

For $i\in T$ and $i\notin S$, the marginal contribution of $i$ to $S$ in
$w$ equals its marginal contribution to $S\cap T$ in $v$. Supermodularity
applied to $(S\cap T)\cup\{i\}$ and $S$ bounds this by the contribution
to $S$ in $v$. Both games use the same nonnegative Shapley weights, so
$$
  v(T)=\sum_{i\in T}\operatorname{Sh}_i(w)
  \le \sum_{i\in T}\operatorname{Sh}_i(v).
$$
Efficiency in $v$ gives the remaining core condition.

## Lean Status

`CoalitionalGame.marginalContrib_mono_of_isConvex` proves the comparison
under inclusion. `CoalitionalGame.shapleyValue_mem_core_of_isConvex` applies
it to the restricted worth function.

## References

- [MSZ Ch.18, Thm 18.32] Maschler, Solan, Zamir, *Game Theory*.
