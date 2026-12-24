/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Equilibrium.Discrete
public import EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSG
public import EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSGBehavioralSerialization
public import EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.Equilibrium
public import EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSGContinuation
public import EconCSLib.GameTheory.ExtensiveGame.Compiler.GameTreeOccurrenceObserved
public import EconCSLib.GameTheory.ExtensiveGame.Compiler.StochasticGameTreeObserved
public import EconCSLib.GameTheory.ExtensiveGame.Compiler.FiniteImperfectObserved

/-!
# Discrete EFG compilation

Public import for the FOSG serializers with exact finite laws and
finite reference observed-EFG compilers.

It extends `Interface.Equilibrium.Discrete` and does not import the analytic
measurable-kernel execution/equilibrium stack. Clients needing that sibling
branch import `Interface.Equilibrium.Analytic` explicitly.
-/
