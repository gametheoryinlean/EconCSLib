/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.CompletePlay
public import EconCSLib.GameTheory.ExtensiveGame.Execution.History
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Length
public import EconCSLib.GameTheory.ExtensiveGame.Execution.StoppedExecution
public import EconCSLib.GameTheory.ExtensiveGame.Execution.StochasticExecution
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Core
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.WellFormed
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Subgame
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Finite
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Quasi
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Recall

/-!
# Controlled histories and bounded execution

This entry combines typed histories, complete plays, stopped execution and
finite laws with payoff-free controlled observations. `Execution.History`
also imports the state-payoff carrier from `Basic`. The controlled information
certificates cover well-formedness, finite games, subgames and recall.
Use `Interface.StructuralCore` for histories and information alone.
Objectives and payoff-aware adapters have separate imports.
-/
