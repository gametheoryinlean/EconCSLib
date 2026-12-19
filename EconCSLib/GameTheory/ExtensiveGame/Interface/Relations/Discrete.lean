/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite
public import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.Morphism
public import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.StochasticNaturality
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelTrajectory
public import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.KernelWeakSimulation
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Operational
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Core
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Subgame
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Recall
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Chance
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Behavior
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Refinement.Structural
public import EconCSLib.GameTheory.ExtensiveGame.Observed.BehaviorRefinement.Structural

/-!
# Discrete and structural EFG relations

Public import for strict structural representation
changes, information refinements, finite-kernel trajectory couplings, and
weak/stuttering simulations. The strict structural tier includes the
payoff-free `ControlledObservedGame.Hom`/`Iso` hierarchy and external root,
recall, and lawful-subgame transport; payoff compatibility is a separate
extension certificate.

It extends `Interface.Execution.Finite` and deliberately excludes
measure-valued infinite paths and the `MeasurableKernelArena` implementation
stack. Continuation/Nash transfer belongs to `Interface.Equilibrium.Discrete`;
analytic execution remains available directly through
`Interface.Execution.Analytic`.
-/
