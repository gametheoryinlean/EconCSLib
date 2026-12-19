/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/

import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite

/-!
# Finite-law execution import boundary

The finite entry provides histories, finite kernels, conditioning and
truncation. Observed chance and controlled execution have separate imports.
-/

example := @Arena.stochasticHistoryLawFrom
example := @Arena.StochasticHistoryPolicy.searchTruncation_sound
example := @FiniteConditionalContinuation.expectRat
example := @KernelArena

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `Arena.pathLaw,
      `MeasurableKernelArena,
      `ProbabilityTheory.Kernel,
      `ExtensiveGame.ObservedChanceGame.withChanceKernel,
      `ExtensiveGame.DiscreteControlledObservedChanceGame,
      `ExtensiveGame.ObservedGame,
      `ExtensiveGame.ControlledObservedGame] do
    if env.contains name then
      throwError "Unexpected import of {name}"
