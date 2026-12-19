/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.History
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Length
public import EconCSLib.GameTheory.ExtensiveGame.Execution.StoppedExecution
public import EconCSLib.GameTheory.ExtensiveGame.Execution.StochasticExecution
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelArena
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelTrajectory
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.HistoryKernel
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.FiniteObservation
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectivePathLaw
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectivePathUtility
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.CertifiedPathApproximation
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.DiscountedPathUtility
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.FiniteCompleteEventPath
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.RealizedInformation
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectiveKernelBehavioralProfile
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ConditionalContinuation
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationTruncation
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationAgreement
public import EconCSLib.GameTheory.ExtensiveGame.Execution.FiniteCompletePath
public import EconCSLib.GameTheory.ExtensiveGame.Execution.FinitePayoff
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Truncation
public import EconCSLib.GameTheory.ExtensiveGame.Execution.TruncationBound
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.PrefixLawCongruence
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.PrunedConditionalContinuation

/-!
# Finite-horizon execution

Execute terminal-aware policies on typed arena histories or on discrete
kernel arenas. `FiniteLaw` supplies exact rational weights. Histories can
record just the states or also the actions. Conditional continuation retains
the entire prefix, and impossible observations return `none`.

The effective path operations answer finite queries. Discounted approximation
requires an explicit error bound. For a supplied probability measure on
infinite paths import `Execution.InfiniteTrajectory` separately.
-/
