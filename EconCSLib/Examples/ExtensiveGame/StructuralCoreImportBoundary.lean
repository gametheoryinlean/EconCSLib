/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.StructuralCore

/-!
# Structural-core positive import boundary

The narrow structural facade exposes the game carriers, occurrence-sensitive
history/play types, root presentations, and pure strategies.
-/

@[expose] public section

example := @Arena
example := @ControlledGame
example := @ControlledGame.isNonPlayerState
example := @ControlledGame.isChanceState
example := @Arena.Reachable
example := @ControlledGame.IsReachable
example := @Arena.History
example := @Arena.unfoldEndpoint
example := @Arena.CompletePlayFromHistory
example := @ExtensiveGame.ControlledObservedGame
example := @ExtensiveGame.ControlledObservedGame.ContinuationRootPresentation
example := @ExtensiveGame.ControlledObservedGame.PureStrategy
example := @ExtensiveGame.ControlledObservedGame.PureProfile
example := @ExtensiveGame.ControlledObservedGame.AllDecisionInfoRepresented
example := @ExtensiveGame.ControlledObservedGame.relabelPlayers
example := @ExtensiveGame.ControlledObservedGame.relabelPureProfileEquiv

namespace ExtensiveGame.StructuralCoreImportBoundary

universe uN uA uS uO uI uP

/-- The controlled-observed carrier preserves independent action and state
universes. In particular, its base action fiber lives with `InfoAction` in
`uA`, while its base state remains in `uS`. -/
example {N : Type uN}
    (G : ControlledObservedGame.{uN, uA, uS, uO, uI, uP} N) :
    ControlledGame.{uN, uA, uS} N :=
  G.base

end ExtensiveGame.StructuralCoreImportBoundary

-- Check absence directly so a change in diagnostic wording cannot affect the test.
run_cmd do
  let env ← Lean.getEnv
  for name in [`ExtensiveGame, `ExtensiveGame.payoff] do
    if env.contains name then
      throwError "The structural facade unexpectedly exposes {name}"
