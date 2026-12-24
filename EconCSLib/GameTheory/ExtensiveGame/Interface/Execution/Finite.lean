/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.ExtensiveGame.Execution.History
import EconCSLib.GameTheory.ExtensiveGame.Execution.Length
import EconCSLib.GameTheory.ExtensiveGame.Execution.StoppedExecution
import EconCSLib.GameTheory.ExtensiveGame.Execution.StochasticExecution
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelArena
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelTrajectory
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.HistoryKernel
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.FiniteObservation
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectivePathLaw
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectivePathUtility
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.CertifiedPathApproximation
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.DiscountedPathUtility
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.FiniteCompleteEventPath
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.RealizedInformation
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectiveKernelBehavioralProfile
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ConditionalContinuation
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationTruncation
import EconCSLib.GameTheory.ExtensiveGame.Execution.FiniteCompletePath
import EconCSLib.GameTheory.ExtensiveGame.Execution.FinitePayoff
import EconCSLib.GameTheory.ExtensiveGame.Execution.Truncation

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
