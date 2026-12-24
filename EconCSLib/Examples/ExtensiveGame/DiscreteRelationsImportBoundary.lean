/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Relations.Discrete

/-!
# Discrete relation import boundary

Strict structural relations, information refinements, PMF trajectory
couplings, and weak simulations do not require infinite path measures or
non-atomic kernels.
-/

example := @Arena.WeakSimulation
example := @Arena.Iso.map_stochasticHistoryLawFrom
example := @ExtensiveGame.ObservedGame.InformationRefinement
example := @KernelArena.Simulation.PolicyMatch

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `ExtensiveGame.Preservation.StrictIso,
      `Arena.pathLaw,
      `MeasurableKernelArena,
      `ProbabilityTheory.Kernel] do
    if env.contains name then
      throwError "Unexpected import of {name}"
