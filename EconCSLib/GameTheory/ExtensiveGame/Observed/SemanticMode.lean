/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

/-!
# Strategy and chance semantic classifications

The tags distinguish the kinds of strategy and chance data supplied to
a bounded complete-history evaluator. They impose no additional laws.
-/

@[expose] public section

namespace ExtensiveGame.ObservedChanceGame

/-- Strategy-space classification used by semantic comparison records.

`discreteGeneral` means a discrete law over behavioral strategies. The concrete
implementation uses finite rational weights. -/
inductive StrategicMode where
  | pure
  | behavioral
  | mixed
  | discreteGeneral
  deriving DecidableEq, Repr

/-- Probability semantics used by a history/path-law evaluator. -/
inductive ChanceSemantics where
  | noChance
  | discretePMF
  deriving DecidableEq, Repr

end ExtensiveGame.ObservedChanceGame
