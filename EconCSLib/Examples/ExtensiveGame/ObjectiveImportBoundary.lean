/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Objective

/-!
# Objective import boundary

The objective facade exposes complete plays, structural termination,
history-sensitive outcomes and winning conditions. The prefix topology
generates a measurable space. Chance execution, probability measures on
infinite paths, equilibrium and analytic kernels have separate imports.
-/

example := @Arena.CompletePlayFromHistory
example := @ControlledGame
example := @ExtensiveGame.ControlledObservedGame
example := @Arena.HasLengthBoundAt
example := @Arena.IsWellFoundedAt
example := @Arena.TerminalHistoryFrom
example := @Arena.TerminalOutcome
example := @Arena.PathOutcome
example := @Arena.CompletePlayFromHistory.resume
example := @Arena.PathOutcome.afterHistory
example := @Arena.WinningCondition
example := @Arena.WinningCondition.afterHistory
example := @Arena.WinningConditionFrom.PrefixDecision
example := @Arena.CompletePlayAgreementCylinderFrom
example := @Arena.Set.IsPrefixOpenOn
example := @Arena.CompletePlayFromHistory.prefixMeasurableSpace
example := @ExtensiveGame.terminalPayoffOutcome
example := @ExtensiveGame.ObservedGame.HasEventClockSignalPerfectRecall
example := @ExtensiveGame.ObservedGame.HasEventClockPublicPerfectRecall
example := @ExtensiveGame.ObservedGame.HasPathwiseWinningStrategy
example := @ExtensiveGame.ObservedGame.HasStrategicWinningStrategy
example := @ExtensiveGame.ObservedGame.QuasiStrategy
example := @ExtensiveGame.ObservedGame.HasWinningQuasiStrategy

-- Former names, private helpers and deferred interfaces must stay unpublished.
run_cmd do
  let env ← Lean.getEnv
  for reserved in [
      `Arena.PathOutcomeFromHistory.continueAt,
      `Arena.WinningConditionFrom.continueAt,
      `Arena.WinningConditionFrom.mem_continueAt_iff] do
    if env.contains reserved then
      throwError "Unexpected public name {reserved}"
  -- These declarations exist under broader imports, checked by InterfaceImportWitnesses.
  for name in [
      `Arena.pathLaw,
      `ExtensiveGame.ObservedChanceGame.withChanceKernel,
      `MeasurableKernelArena] do
    if env.contains name then
      throwError "Unexpected import of {name}"
