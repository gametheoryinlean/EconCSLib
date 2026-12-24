/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure

/-!
# Controlled infrastructure facade

Check the public history, finite-strategy and recall declarations through
the infrastructure facade alone.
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
