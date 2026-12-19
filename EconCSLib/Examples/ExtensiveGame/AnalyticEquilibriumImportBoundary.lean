/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Equilibrium.Analytic

/-!
# Analytic equilibrium import boundary

The analytic equilibrium layer reuses the discrete equilibrium surface and
adds measurable-kernel path utility and
continuation semantics, while Restart and Compilation remain independent
branches.
-/

example := @ExtensiveGame.ObservedChanceGame.finiteKuhn_isNash_iff
example := @ExtensiveGame.ObservedGame.MeasurableHistoryModel.PathUtility
open ExtensiveGame.ObservedGame in
example := @MeasurableHistoryModel.BoundedPathUtility.IsNashOnPresentation

/-! Conditional laws require an explicit positive-mass witness. -/

open MeasureTheory
open ExtensiveGame.ObservedGame

example {G : ExtensiveGame.ObservedGame Unit ℝ}
    {model : MeasurableHistoryModel G}
    {presentation : MeasurableKernelPresentation G model}
    (profile : presentation.KernelBehavioralProfile)
    [MeasurableKernelPresentation.KernelBehavioralProfile.ConditionalContinuation profile]
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (initialHistory root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass initialHistory root ≠ 0) :
    Measure (ℕ → model.toArena.PathEvent) := by
  fail_if_success exact profile.conditionalContinuationEventPathMeasure initialHistory root
  exact profile.conditionalContinuationEventPathMeasure initialHistory root hpositive

-- Former names, private helpers and deferred interfaces must stay unpublished.
run_cmd do
  let env ← Lean.getEnv
  for reserved in [
      `ExtensiveGame.ObservedGame.ArbitraryMeasurePureProfileLaw,
      `ExtensiveGame.ObservedChanceGame.SequentialDecisionEvaluator] do
    if env.contains reserved then
      throwError "Unexpected public name {reserved}"
  -- These declarations exist under broader imports, checked by InterfaceImportWitnesses.
  for name in [
      `ExtensiveGame.ObservedGame.MeasurableKernelPresentation.KernelBehavioralProfile ++
        `IsFreshRestartStateCompatibleAt,
      `GameTree.Kuhn_exists_occurrencePureSPE] do
    if env.contains name then
      throwError "Unexpected import of {name}"
