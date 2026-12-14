---
id: game_theory.cooperative_game.shapley_value_efficient
title: Shapley Value Is Efficient
kind: theorem
status: staged
primary_topic: game_theory.cooperative_game
topics:
  - game_theory.cooperative_game
  - game_theory.cooperative_game.shapley_value
uses:
  - game_theory.cooperative_game.shapley_value
  - game_theory.cooperative_game.shapley_axioms
lean:
  modules:
    - EconCSLib.GameTheory.CoalitionalGame.ShapleyValue
  declarations:
    - CoalitionalGame.shapleyWeight
    - CoalitionalGame.sum_filter_not_mem_eq_sum_mem_erase
    - CoalitionalGame.sum_filter_not_mem_comm
    - CoalitionalGame.sum_shapleyValue
    - CoalitionalGame.shapleyValue_isEfficient
    - CoalitionalGame.shapleyValue_satisfiesEfficiency
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - coalitional-game
  - shapley-value
  - efficiency
---

# Shapley Value Is Efficient

**Theorem.** The Shapley value distributes the worth of the grand coalition:
$$
  \sum_{i \in N} \operatorname{Sh}_i(v)=v(N).
$$

## Proof Sketch

Expand the Shapley formula and exchange the sums over players and predecessor
coalitions. Reindexing the positive terms `(i, S)` with `i ∉ S` to `(T, i)` via
`T = S ∪ {i}` and exchanging the order of summation in the negative terms groups
the total sum by coalition `T ⊆ N`. Every proper nonempty coalition `∅ ≠ T ⊂ N`
appears with equal positive and negative weights
$|T|!(|N|-|T|)!/|N|!$ and cancels identically, leaving $v(N)-v(\varnothing)=v(N)$.

## Lean Status

Proved in `EconCSLib.GameTheory.CoalitionalGame.ShapleyValue` via
`CoalitionalGame.sum_shapleyValue`, `CoalitionalGame.shapleyValue_isEfficient`,
and `CoalitionalGame.shapleyValue_satisfiesEfficiency`, together with reusable
coalition-sum reindexing lemmas.

## References

- [MSZ Ch.18, Thm 18.18] Maschler, Solan, Zamir, *Game Theory*.
