/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Infinite

/-!
# Infinite discrete execution import boundary

Infinite finite-law-driven paths intentionally introduce supplied probability
measures while remaining independent of both kernel construction and the
non-atomic `MeasurableKernelArena` stack.
-/

example := @Arena.stochasticHistoryLawFrom
example := @Arena.pathMarginal
example := @Arena.pathLaw
example := @MeasureTheory.ProbabilityMeasure

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `MeasurableKernelArena] do
    if env.contains name then
      throwError "Unexpected import of {name}"
