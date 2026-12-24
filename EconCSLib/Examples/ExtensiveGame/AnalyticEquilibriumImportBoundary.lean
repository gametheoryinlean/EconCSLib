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
adds measurable-kernel path utility and continuation semantics, including
fresh-clock laws and equilibrium predicates. Restart compatibility and
concrete compilation require separate imports.
-/

example := @ExtensiveGame.ObservedChanceGame.finiteKuhn_isNash_iff
open Arena.StochasticHistoryPolicy in
example := @integral_pathLaw_sub_stoppedExpectedPayoffFrom_le_radius_ae
open ExtensiveGame.ObservedGame.MeasurableKernelPresentation in
example := @ProfileAssembly.IsNashAmongIntegrableDeviations
example := @ExtensiveGame.ObservedGame.MeasurableHistoryModel.PathUtility
open ExtensiveGame.ObservedGame in
example := @MeasurableHistoryModel.BoundedPathUtility.IsTailNashOnPresentation

/-! Conditional laws require an explicit positive-mass witness. -/

open MeasureTheory
open ExtensiveGame.ObservedGame

run_cmd do
  unless (← Lean.getEnv).contains
      (`ExtensiveGame.ObservedGame.MeasurableKernelPresentation.KernelBehavioralProfile ++
        `freshRestartStatePathMeasure) do
    throwError "Expected the fresh-clock path measure in the analytic equilibrium facade"

example := @MeasurableHistoryModel.BoundedPathUtility.IsFreshRestartStandardSubgamePerfect

example {G : ExtensiveGame.ObservedGame Unit ℝ}
    {model : MeasurableHistoryModel G}
    {presentation : MeasurableKernelPresentation G model}
    (profile : presentation.KernelBehavioralProfile)
    [StandardBorelSpace (ℕ → model.toArena.PathEvent)]
    [Nonempty (ℕ → model.toArena.PathEvent)]
    (root : CompleteHistory G)
    (hpositive : profile.canonicalContinuationPrefixMass root ≠ 0) :
    Nonempty (Measure (ℕ → model.toArena.PathEvent)) := by
  refine ⟨?_⟩
  fail_if_success exact profile.conditionalContinuationEventPathMeasure root
  exact profile.conditionalContinuationEventPathMeasure root hpositive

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
      `ExtensiveGame.FOSG.Sequentialization.weakSerialization,
      `StochasticGameTree.toObservedChanceGame,
      `GameTree.Kuhn_exists_occurrencePureSPE] do
    if env.contains name then
      throwError "Unexpected import of {name}"
