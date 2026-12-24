/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Infinite
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.AnalyticLaw
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Arena
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Execution
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Endpoint
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.StatePath
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.DiscreteBridge
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.HistoryPath
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.EventPath
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteExecution
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.EffectivePathLaw
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.CertifiedPathApproximation
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteRealizedInformation
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteCompleteEventPath
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.FiniteExecution
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.ObservedEvent
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.RealizedInformation
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.KernelBridge
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Realized
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.MeasurableHistory
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.Core
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.ProfileAssembly
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.EffectiveBehavioralProfile
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Measurable
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.ProfileAssembly
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Countable

/-!
# Measurable execution and policy presentations

Extends `Interface.Execution.Infinite` with measurable state, history and
event kernels, their trajectories, and bridges from finite laws. The
`Observed.Controlled.Compat.AnalyticLaw` adapter relates controlled laws to
observed games. Presentation modules assemble measurable profiles and
realize abstract information actions as legal concrete bundles.

Finite queries use separately supplied effective data. Import
`Interface.Equilibrium.Analytic` for utility and conditional continuation
theorems, and `Interface.Restart` for a fresh clock.
-/
