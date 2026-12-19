/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Relations.Discrete
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Continuation
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Objective
public import EconCSLib.GameTheory.ExtensiveGame.Observed.BehaviorMorphism
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Refinement.Termination
public import EconCSLib.GameTheory.ExtensiveGame.Observed.BehaviorRefinement.Execution
public import EconCSLib.GameTheory.ExtensiveGame.Observed.MorphismHierarchy
public import EconCSLib.GameTheory.ExtensiveGame.Observed.SPE
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Semantics
public import EconCSLib.GameTheory.ExtensiveGame.Observed.PerfectRecall
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Realization
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Mixed
public import EconCSLib.GameTheory.ExtensiveGame.Observed.General
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Continuation
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Kuhn
public import EconCSLib.GameTheory.ExtensiveGame.Observed.DeferredSampling.Realization
public import EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Realization
public import EconCSLib.GameTheory.ExtensiveGame.Observed.LawEquivalence
public import EconCSLib.GameTheory.ExtensiveGame.Observed.StrategyBridge
public import EconCSLib.GameTheory.ExtensiveGame.Observed.FinitePureNash
public import EconCSLib.GameTheory.ExtensiveGame.Observed.FiniteMeasureStrategy

/-!
# Equilibrium under bounded execution

Extends `Interface.Relations.Discrete` with pure, behavioral and mixed
strategy semantics, continuation games and subgame perfection on lawful
systems. General strategies here use finite laws over behavioral strategies.
Kuhn realization keeps the relevant recall and finiteness hypotheses.
The exact pure Nash check requires enumerable information and action data.
Measurable trajectories and concrete compilers have separate imports.
-/
