/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Equilibrium.Discrete

/-!
# Discrete equilibrium import boundary

Finite-fuel pure, behavioral, mixed, and Kuhn equilibrium semantics remain
available without the measure-valued execution and path-utility layers.
-/

example := @ExtensiveGame.ObservedChanceGame.FinitePureNash.check
example := @ExtensiveGame.ObservedChanceGame.FinitePureNash.find
example := @ExtensiveGame.ObservedGame.FinitePureProfileLaw.marginal
example := @ExtensiveGame.ObservedGame.Iso.isPureNashOnRootsAtFuel_iff
example := @ExtensiveGame.ObservedChanceGame.Iso.isBehavioralNashOnRootsAtFuel_iff
example := @ExtensiveGame.ObservedChanceGame.finiteKuhn_isNash_iff
example := @ExtensiveGame.ObservedChanceGame.finiteLawMixedToBehavioral_boundedHistoryLaw
example := @ExtensiveGame.ObservedChanceGame.finiteKuhn_boundedHistoryLaw_specialization
example := @ExtensiveGame.ObservedGame.DiscreteGeneralStrategy
example := @ExtensiveGame.ObservedGame.DiscreteGeneralProfile.behavioralProfileLaw
example := @ExtensiveGame.ObservedChanceGame.BoundedCompleteHistorySemantics
open ExtensiveGame.ObservedChanceGame in
example := @BoundedCompleteHistorySemantics.CompleteHistoryLawRealization
example := @ExtensiveGame.ControlledObservedGame.ContinuationSemantics
example := @ExtensiveGame.ControlledObservedGame.terminalObjectiveContinuationGameForm
example := @ExtensiveGame.ControlledObservedGame.pathObjectiveContinuationGameForm
example := @ExtensiveGame.ControlledObservedGame.IsPureTerminalNashOnRoots
example := @ExtensiveGame.ControlledObservedGame.IsPureTerminalSubgamePerfectOn
example := @ExtensiveGame.ControlledObservedGame.IsPureTerminalStandardSubgamePerfect
example := @ExtensiveGame.ControlledObservedGame.IsPurePathStandardSubgamePerfect
example := @ExtensiveGame.ControlledObservedGame.Iso.TerminalObjectiveCompatible
example := @ExtensiveGame.ControlledObservedGame.Iso.terminalObjective_isNash_iff
example := @ExtensiveGame.ControlledObservedGame.InformationRefinement.TerminalObjectiveCompatible
open ExtensiveGame.ControlledObservedGame in
example := @InformationRefinement.terminalObjective_isNash_of_map
open ExtensiveGame.ControlledObservedGame in
example := @ContinuationSemantics.IsEvaluatorContinuationEquilibriumAt
open ExtensiveGame.ControlledObservedGame in
example := @ContinuationSemantics.isEvaluatorContinuationEquilibriumAt_iff_of_surjective
example := @ExtensiveGame.ObservedGame.ofControlledObservedGame
example := @ExtensiveGame.ObservedGame.relabelPlayers
example := @ExtensiveGame.ObservedGame.relabelPureProfileEquiv
example := @ExtensiveGame.ObservedGame.ContinuationSemantics.toIndexedGameFormOnPresentation
example := @ExtensiveGame.ObservedGame.terminalContinuationGameForm_eq_terminalObjective

-- Former names, private helpers and deferred interfaces must stay unpublished.
-- In particular the continuation-family proof is private to Observed.Continuation.
run_cmd do
  let env ← Lean.getEnv
  for reserved in [
      `ExtensiveGame.ObservedGame.ArbitraryMeasurePureProfileLaw,
      `ExtensiveGame.ObservedGame.GeneralStrategy,
      `ExtensiveGame.ObservedGame.GeneralProfile,
      `ExtensiveGame.ObservedGame.BehavioralStrategy.toGeneral,
      `ExtensiveGame.ObservedGame.BehavioralProfile.toGeneral,
      `ExtensiveGame.ObservedGame.PureStrategy.toGeneral,
      `ExtensiveGame.ObservedGame.PureProfile.toGeneral,
      `ExtensiveGame.ObservedGame.GeneralProfile.behavioralProfileLaw,
      `ExtensiveGame.ObservedGame.GeneralProfile.deviate,
      `ExtensiveGame.ObservedGame.GeneralProfile.deviate_same,
      `ExtensiveGame.ObservedGame.GeneralProfile.deviate_of_ne,
      `ExtensiveGame.ObservedGame.Iso.isPureNashOnRootsAtFuel_iff_viaContinuationFamily,
      `ExtensiveGame.ObservedGame.InformationRefinement ++
        `isPureNashOnRootsAtFuel_of_map_viaContinuationSimulation,
      `ExtensiveGame.ObservedChanceGame.Iso ++
        `isBehavioralNashOnRootsAtFuel_iff_viaInformationRefinement] do
    if env.contains reserved then
      throwError "Unexpected public name {reserved}"
  -- These declarations exist under broader imports, checked by InterfaceImportWitnesses.
  for name in [
      `Arena.pathLaw,
      `MeasurableKernelArena,
      `ProbabilityTheory.Kernel,
      `ExtensiveGame.ObservedGame.MeasurableHistoryModel.PathUtility] do
    if env.contains name then
      throwError "Unexpected import of {name}"
