/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.Infrastructure
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.Morphism
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.DiscreteLaw
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law.DiscretePath
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.AnalyticLaw
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Semantics
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Semantics

/-!
# Controlled API import boundaries

The two canonical aggregate facades re-export declarations from their
responsibility leaves while remaining declaration-free. The controlled
payoff-free families and state-payoff adapters elaborate together under
disjoint namespaces.
-/

@[expose] public section

example :=
  @ExtensiveGame.ControlledObservedGame
example :=
  @ExtensiveGame.ControlledObservedGame.FiniteEFGHypotheses
example :=
  @ExtensiveGame.ControlledObservedGame.RecallCertificate
example :=
  @ExtensiveGame.ControlledObservedGame.PureStrategyAvailabilityCertificate
example :=
  @ExtensiveGame.ControlledObservedGame.ReachablePureStrategyModelCertificate
example :=
  @ExtensiveGame.ControlledObservedGame.SignalTraceBuilder
example :=
  @ExtensiveGame.ControlledObservedGame.HasEventClockSignalPerfectRecall
example :=
  @ExtensiveGame.ControlledObservedGame.SubgameSystem
example :=
  @ExtensiveGame.ControlledObservedGame.Iso
example :=
  @ExtensiveGame.ControlledObservedGame.Iso.mapSubgameSystem
example :=
  @ExtensiveGame.ControlledObservedGame.Iso.perfectRecall_iff
example :=
  @ExtensiveGame.ControlledObservedGame.ContinuationSemantics
example :=
  @ExtensiveGame.ControlledObservedGame.ContinuationSemantics.IsEvaluatorContinuationEquilibriumAt
example :=
  @ExtensiveGame.ControlledObservedGame.CompletePathLawSemantics
example :=
  @ExtensiveGame.ControlledObservedGame.CompletePathLawSemantics.HistoryTransformLawEquivalentAt
example :=
  @ExtensiveGame.ControlledObservedGame.CompletePathLawSemantics.TerminalHistoryLawEquivalentAt
example :=
  @ExtensiveGame.DiscreteControlledObservedChanceGame
example :=
  @ExtensiveGame.ObservedGame.ContinuationSemantics.Profile
example :=
  @ExtensiveGame.ObservedGame.PayoffCompatibleIso
example :=
  @ExtensiveGame.ObservedGame.pureStrategy_toControlled
example :=
  @ExtensiveGame.ObservedChanceGame.toDiscreteControlledObservedChanceGame
example :=
  @ExtensiveGame.ObservedChanceGame.ofDiscreteControlledObservedChanceGame
example :=
  @ExtensiveGame.ObservedChanceGame.ofDiscreteControlledObservedChanceGame_toControlled
example :=
  @ExtensiveGame.ObservedChanceGame.ofDiscreteControlledObservedChanceGame_toControlled_payoff

open ExtensiveGame.ObservedGame.MeasurableKernelPresentation in
example := @kernelBehavioralCompletePathLawSemantics_realizesExecution

namespace ExtensiveGame.ControlledApiImportBoundary

universe uN uU uA uS uO uI uP

/-- The payoff-aware projection preserves independent action and state
universes: the result uses `uA` for both base and information actions, and
retains `uS` for the base state. -/
example {N : Type uN} {U : Type uU}
    (G : ObservedGame.{uN, uU, uA, uS, uO, uI, uP} N U) :
    ControlledObservedGame.{uN, uA, uS, uO, uI, uP} N :=
  G.toControlledObservedGame

end ExtensiveGame.ControlledApiImportBoundary
