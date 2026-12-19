/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.Basic
public import EconCSLib.GameTheory.StrategicGame.NashEquilibrium

/-!
# Interpreting a game form as a strategic game

An outcome utility turns a deterministic game form into a strategic game.
The two Nash predicates then coincide by definition. Keeping this bridge
separate lets the other game forms import just the deterministic definitions.
-/

@[expose] public section

namespace GameForm

variable {N : Type*}

/-- Interpret a game form as the existing `StrategicGame` using an outcome
utility function. -/
def toStrategicGame (G : GameForm N) {U : Type*}
    (utility : G.Outcome → N → U) :
    StrategicGame N U where
  strategy := G.Strategy
  payoff σ := utility (G.outcome σ)

/-- `GameForm.IsNash` is exactly Nash equilibrium in its strategic-game
interpretation. -/
theorem isNash_iff_toStrategicGame
    {U : Type*} [DecidableEq N] [Preorder U]
    (G : GameForm N) (utility : G.Outcome → N → U)
    (σ : G.Profile) :
    G.IsNash utility σ ↔
      _root_.IsNashEquilibrium (G.toStrategicGame utility) σ :=
  Iff.rfl

end GameForm
