/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Core

/-!
# Controlled morphism core import boundary

The structural leaf exposes morphism carriers, maps, strict isomorphisms, and
their algebra without importing lawful-subgame, recall, finite-EFG, or
structural history-length infrastructure.
-/

example := @ExtensiveGame.ControlledObservedGame.Hom
example := @ExtensiveGame.ControlledObservedGame.InformationRefinement
example := @ExtensiveGame.ControlledObservedGame.Iso
example := @ExtensiveGame.ControlledObservedGame.Iso.strategyEquiv
example := @ExtensiveGame.ControlledObservedGame.Iso.trans_assoc

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `ExtensiveGame.ControlledObservedGame.RecallCertificate,
      `ExtensiveGame.ControlledObservedGame.SubgameSystem,
      `ExtensiveGame.ControlledObservedGame.Iso.mapSubgameSystem,
      `ExtensiveGame.ControlledObservedGame.Iso.perfectRecall_iff,
      `ExtensiveGame.ControlledObservedGame.FiniteEFGHypotheses,
      `Arena.HasLengthBoundFrom] do
    if env.contains name then
      throwError "Unexpected import of {name}"
