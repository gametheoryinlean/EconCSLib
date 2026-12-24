/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Recall

/-!
# Recall import boundary

The payoff-free recall leaf exposes general represented-decision witnesses and
recall certificates without importing finite-EFG or structural history-length
infrastructure.
-/

example := @ExtensiveGame.ControlledObservedGame.DecisionInfoWitness
example := @ExtensiveGame.ControlledObservedGame.RecallCertificate
example := @ExtensiveGame.ControlledObservedGame.SignalRecallCertificate
example := @ExtensiveGame.ControlledObservedGame.PublicRecallCertificate
example := @ExtensiveGame.ControlledObservedGame.SignalTraceBuilder
example := @ExtensiveGame.ControlledObservedGame.SignalTraceBuilder.HasPerfectRecall
example := @ExtensiveGame.ControlledObservedGame.HasEventClockSignalPerfectRecall
example := @ExtensiveGame.ControlledObservedGame.HasEventClockPublicPerfectRecall
example := @ExtensiveGame.ControlledObservedGame.eventClockSignalTraceBuilder

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `ExtensiveGame.ControlledObservedGame.FiniteEFGHypotheses,
      `Arena.HasLengthBoundFrom] do
    if env.contains name then
      throwError "Unexpected import of {name}"
