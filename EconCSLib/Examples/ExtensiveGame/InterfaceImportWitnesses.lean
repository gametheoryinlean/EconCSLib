/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.BehaviorStrategy
import EconCSLib.GameTheory.ExtensiveGame.Interface.Compilation.Discrete
import EconCSLib.GameTheory.ExtensiveGame.Interface.Preservation
import EconCSLib.GameTheory.ExtensiveGame.Interface.Restart
import EconCSLib.Examples.ExtensiveGame.FiniteImperfectCompilation
import EconCSLib.Examples.ExtensiveGame.HistoryDiamond
import EconCSLib.Examples.ExtensiveGame.TerminalStoppedExecution

/-!
# Positive witnesses for narrow extensive-game import tests

Each declaration checked for absence by a `for name` guard in a sibling
import test must elaborate here under the broader imports. A misspelled or
retired sentinel would otherwise make an absence check vacuous. Keep the
`reserved` lists separate. They record names that should stay unpublished.
-/

example := @Arena.HasLengthBoundFrom
example := @Arena.pathLaw
example := @Examples.HistoryDiamond.arena
example := @Examples.ImperfectInformation.tiny
example := @Examples.TerminalStoppedExecution.arena
example := @ExtensiveGame
example := @ExtensiveGame.BehaviorStrategy
example := @ExtensiveGame.ControlledObservedGame
example := @ExtensiveGame.ControlledObservedGame.CompletePathLawSemantics
example := @ExtensiveGame.ControlledObservedGame.FiniteEFGHypotheses
example := @ExtensiveGame.ControlledObservedGame.Iso.mapSubgameSystem
example := @ExtensiveGame.ControlledObservedGame.Iso.perfectRecall_iff
example := @ExtensiveGame.DiscreteControlledObservedChanceGame
example := @ExtensiveGame.FOSG.Sequentialization.observedChanceGame
example := @ExtensiveGame.FOSG.Sequentialization.weakSerialization
example := @ExtensiveGame.ObservedChanceGame.withChanceKernel
example := @ExtensiveGame.ObservedGame
example := @ExtensiveGame.ObservedGame.Iso.isPureNashOnRootsAtFuel_iff
example := @ExtensiveGame.ObservedGame.Iso.isPureNashOnRoots_iff
example := @ExtensiveGame.ObservedGame.MeasurableHistoryModel.PathUtility
open ExtensiveGame.ObservedGame in
example := @MeasurableKernelPresentation.KernelBehavioralProfile.IsFreshRestartStateCompatibleAt
example := @ExtensiveGame.Preservation.StrictIso
example := @ExtensiveGame.payoff
example := @FiniteImperfectGame.ObservedChanceCompiler.toObservedChanceGame
example := @GameForm.IsNash
example := @GameTree.Kuhn_exists_occurrencePureSPE
example := @GameTree.toOccurrenceObservedGame
example := @KernelArena
example := @MeasurableKernelArena
example := @ProbabilityTheory.Kernel
example := @StochasticGameTree.toObservedChanceGame
example := @ExtensiveGame.ControlledObservedGame.RecallCertificate
example := @ExtensiveGame.ControlledObservedGame.SubgameSystem
example := @KernelArena.StateHistoryPolicy.freshPrefixLaw
