/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Preservation

/-!
# Preservation facade import boundary

The recommended preservation facade resolves every advertised relation
strength without placing measure-valued law vocabulary in the discrete
relations facade.
-/

example := @ExtensiveGame.ControlledObservedGame.CompletePathLawSemantics
example := @ExtensiveGame.Preservation.StructuralHom
example := @ExtensiveGame.Preservation.StrictIso
example := @ExtensiveGame.Preservation.InformationRefinement
example := @ExtensiveGame.Preservation.WeakSimulation
example := @ExtensiveGame.Preservation.CompleteHistoryLawRealization
example := @ExtensiveGame.Preservation.CompletePathLawRealization
example := @ExtensiveGame.Preservation.PathLawCoupling
example := @ExtensiveGame.Preservation.StrictCompilerPreservation
example := @ExtensiveGame.Preservation.WeakCompilerPreservation

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `KernelArena.StateHistoryPolicy.freshPrefixLaw,
      `GameForm.IsNash,
      `ExtensiveGame.ObservedGame.Iso.isPureNashOnRoots_iff] do
    if env.contains name then
      throwError "Unexpected import of {name}"
