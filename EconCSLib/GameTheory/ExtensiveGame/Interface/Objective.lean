/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Core
public import EconCSLib.GameTheory.ExtensiveGame.Execution.Objective
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Quasi
public import EconCSLib.GameTheory.ExtensiveGame.Observed.SignalRecall
public import EconCSLib.GameTheory.ExtensiveGame.Winning.Basic
public import EconCSLib.GameTheory.ExtensiveGame.Winning.Topology

/-!
# Objectives and winning predicates

Extends `Interface.Core` with history objectives, signal recall, pathwise
and strategic winning, and the topology of prefixes. Bounded finite laws
remain available. Determinacy theorems and infinite path measures require
separate imports.
-/
