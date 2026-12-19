/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Analytic

/-!
# Analytic execution import boundary

The analytic execution facade includes measurable-kernel execution and
presentation assembly. Equilibrium transfer and fresh-restart compatibility
remain opt-in.
-/

@[expose] public section

example := @MeasurableKernelArena
example {N U : Type*} (G : ExtensiveGame.ObservedGame N U) :
    Nonempty (ExtensiveGame.ObservedGame.MeasurableHistoryModel G) :=
  ⟨ExtensiveGame.ObservedGame.MeasurableHistoryModel.discrete G⟩

namespace CompleteInformationMeasurableInstanceBoundary

open ExtensiveGame

variable {N U : Type*} (base : ExtensiveGame N U) (i : N)

/-- Complete information uses the decision histories of the given base game. -/
abbrev observed :=
  ObservedGame.completeInformation base

/-- A caller-selected measurable space on complete histories is inherited by
the generated observation and information carriers. -/
example [MeasurableSpace (base.toArena.HistoryFrom base.init)] :
    MeasurableSpace ((observed base).InfoState i) :=
  inferInstance

end CompleteInformationMeasurableInstanceBoundary

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `ExtensiveGame.ObservedGame.MeasurableHistoryModel.PathUtility,
      `ExtensiveGame.ObservedGame.Iso.isPureNashOnRootsAtFuel_iff,
      `ExtensiveGame.ObservedGame.MeasurableKernelPresentation.KernelBehavioralProfile ++
        `IsFreshRestartStateCompatibleAt] do
    if env.contains name then
      throwError "Unexpected import of {name}"
