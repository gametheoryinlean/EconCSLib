/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Restart

/-!
# Fresh restart import boundary

Fresh-restart compatibility extends equilibrium independently of the compiler
branch. Reference compilers and FOSG serialization remain opt-in through
`Interface.Compilation.Discrete`.
-/

open ExtensiveGame.ObservedGame in
example := @MeasurableKernelPresentation.KernelBehavioralProfile.IsFreshRestartStateCompatibleAt

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `GameTree.Kuhn_exists_occurrencePureSPE,
      `GameTree.toOccurrenceObservedGame,
      `StochasticGameTree.toObservedChanceGame,
      `FiniteImperfectGame.ObservedChanceCompiler.toObservedChanceGame,
      `ExtensiveGame.FOSG.Sequentialization.observedChanceGame,
      `ExtensiveGame.FOSG.Sequentialization.weakSerialization] do
    if env.contains name then
      throwError "Unexpected import of {name}"
