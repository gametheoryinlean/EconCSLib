---
id: game_theory.strategic_game.dominance.solvable_unique_nash
primary_topic: game_theory.strategic_game
topics:
  - game_theory.strategic_game
  - game_theory.strategic_game.dominance
title: Solvable Games Have A Unique Nash Equilibrium
kind: proposition
status: staged
uses:
  - game_theory.strategic_game.dominance.dominance_solvable_game
  - game_theory.strategic_game.dominance.nash_is_rationalizable
lean:
  modules:
    - EconCSLib.GameTheory.StrategicGame.IESDS
  declarations:
    - StrategicGame.exists_rationalizable_ge
    - StrategicGame.dominance_solvable_unique_nash
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - strategic-game
  - rationalizability
  - nash-equilibrium
---

# Solvable Games Have A Unique Nash Equilibrium

Suppose each player has a finite strategy set. If simultaneous iterated
elimination of strictly dominated pure strategies leaves exactly one profile,
that profile is the unique pure Nash equilibrium.

## Proof Sketch

Let $s$ be the surviving profile. Fix a player and a deviation. Among the
payoffs attainable against the other players’ actions in $s$, choose a maximal
payoff at least as high as the deviation payoff. This is possible because the
player has finitely many actions.

An action attaining this maximal payoff survives every round. A strategy
eliminating it would have to give a strictly higher payoff against $s$, since
$s$ survives that round. Replacing the player’s action in $s$ by this surviving
action therefore gives another surviving profile. By uniqueness it equals $s$,
so the original deviation pays no more than staying at $s$. This proves
existence. Every pure Nash equilibrium survives all rounds, giving uniqueness.

## Lean scope

The Lean proof uses the library’s pure-strategy elimination rule and preordered
payoffs. Only individual strategy sets must be finite. The proof does not
formalize the general compact continuous setting of MFoGT.

## References

- [MFoGT, Cor. 4.5.5] Laraki, Renault, and Sorin, *Mathematical Foundations of Game Theory*. If the game is solvable, it has a unique Nash equilibrium.
