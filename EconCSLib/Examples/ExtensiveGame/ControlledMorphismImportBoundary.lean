/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism

/-!
# Controlled morphism facade

Check the public structural, subgame, recall and objective transports
through the morphism facade alone.
-/

@[expose] public section

example :=
  @ExtensiveGame.ControlledObservedGame.Iso
example :=
  @ExtensiveGame.ControlledObservedGame.Iso.mapSubgameSystem
example :=
  @ExtensiveGame.ControlledObservedGame.Iso.perfectRecall_iff
example :=
  @ExtensiveGame.ControlledObservedGame.InformationRefinement.terminalObjective_isNash_of_map
