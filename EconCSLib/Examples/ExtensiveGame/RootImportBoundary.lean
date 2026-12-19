/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib

/-!
# Root-aggregate import boundary

The root exports finite execution and existing structural tree results,
including extraction and stochastic and imperfect-information frontends.
Occurrence compilers, examples and path measures require explicit imports.
-/

example := @Arena.stochasticHistoryLawFrom
example := @GameTree.value

example := @GameTree.Kuhn_exists_SPE
example := @GameTree.Kuhn_exists_NE
example := @ExtensiveGame.FiniteExtractable
example := @GameTree.zermelo_determinacy
example := @FiniteImperfectGame
example := @StochasticGameTree

-- Former names, private helpers and deferred interfaces must stay unpublished.
run_cmd do
  let env ← Lean.getEnv
  for reserved in [
      `Arena.play] do
    if env.contains reserved then
      throwError "Unexpected public name {reserved}"
  -- These declarations exist under broader imports, checked by InterfaceImportWitnesses.
  for name in [
      `Examples.HistoryDiamond.arena,
      `Examples.TerminalStoppedExecution.arena,
      `Arena.pathLaw,
      `MeasurableKernelArena,
      `GameTree.Kuhn_exists_occurrencePureSPE,
      `ExtensiveGame.BehaviorStrategy] do
    if env.contains name then
      throwError "Unexpected import of {name}"
