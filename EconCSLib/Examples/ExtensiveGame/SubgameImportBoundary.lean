/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib
meta import Lean

/-!
# Deterministic subgames through the stable import

Clients can re-root a game without importing the real-simplex behavior layer.
-/

example := @ExtensiveGame.subgameAt_init
example := @ExtensiveGame.subgameAt_mover
example := @ExtensiveGame.subgameAt_payoff
example := @ExtensiveGame.subgameAt_next

example {N U : Type*} (G : ExtensiveGame N U) (root : G.State)
    [(s : G.State) → Fintype (G.Action s)] (s : (G.reachableSubgameAt root).State) :
    Fintype ((G.reachableSubgameAt root).Action s) := inferInstance

run_cmd do
  if (← Lean.getEnv).contains `ExtensiveGame.BehaviorStrategy then
    throwError "The real-simplex behavior layer requires an explicit import"
