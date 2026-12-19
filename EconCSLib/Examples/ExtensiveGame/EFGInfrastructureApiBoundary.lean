/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Restart
public import EconCSLib.GameTheory.GameForm.LimitNash

/-!
# EFG infrastructure API boundary

This compilation guard fixes three infrastructure decisions:

* declared or designated roots are not named standard subgame roots;
* equilibrium on a supplied root system is named `SubgamePerfectOn`, while
  complete coverage is named `StandardSubgamePerfect`;
* certificate-specific restart equilibrium routes are private, and consumers
  use the canonical state-compatibility transfer.

It also checks that the full discrete-to-analytic infinite-path law bridge is
available from the analytic/restart tier.
-/

@[expose] public section

example := @Arena.pathLaw_eq_historyKernelArena_toMeasurable_pathMeasure_iff
example := @Arena.pathLaw_eq_of_executable_jointPrefixes

open ExtensiveGame.ObservedGame.MeasurableHistoryModel.BoundedPathUtility in
example := @isNashAt_iff_isNashAtContinuation_of_compatible

open ExtensiveGame.ObservedGame.MeasurableHistoryModel.BoundedPathUtility in
example := @isFreshRestartStandardSubgamePerfect_iff_isStandardSubgamePerfect_of_compatible

-- Former names, private helpers and deferred interfaces must stay unpublished.
run_cmd do
  let env ← Lean.getEnv
  for reserved in [
      `ContinuationGameForm.IsSubgameRoot,
      `IndexedContinuationGameForm.IsSPEForPayoff,
      `ExtensiveGame.ObservedGame.IsSubgameRoot,
      `ExtensiveGame.ObservedGame.MeasurableHistoryModel.BoundedPathUtility ++
        `isNashAt_iff_isNashAtContinuation_of_partialStepCompatible] do
    if env.contains reserved then
      throwError "Unexpected public name {reserved}"
