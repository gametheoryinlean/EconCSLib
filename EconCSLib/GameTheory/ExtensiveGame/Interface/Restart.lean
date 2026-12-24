/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Equilibrium.Analytic
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.FiniteExecution
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Equilibrium
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Factorization

/-!
# Changing the continuation clock

Extends `Interface.Equilibrium.Analytic` with finite execution, factorization
and equilibrium transfer for a fresh clock. A retained prefix keeps its
absolute time. A fresh restart begins at zero and normalizes the incoming
event marker. The two laws need compatibility evidence.

Nash and subgame-perfect transfers require compatibility for the chosen
profile and its unilateral deviations at the relevant roots. Conditioning
on a positive prefix does not specify a law at a null history.
-/
