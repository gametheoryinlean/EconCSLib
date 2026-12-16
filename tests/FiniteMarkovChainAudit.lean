/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.Examples.FiniteMarkovChain
import EconCSLib.Examples.ExtensiveGame.FiniteMarkovChainSemantics
import Lean
import Lean.Replay
import Lean.Meta.Constructions.CtorIdx
import Lean.Compiler.ImplementedByAttr

/-!
# Finite-chain computability and proof audit

Inspect declarations owned by both finite-chain library modules and all three
examples, including private and generated declarations. The executable module
and the examples must contain no noncomputable declaration. The analytic leaf
may contain only the reviewed noncomputable declarations listed in
`reviewedNoncomputable`; an unlisted one, or a listed one that is missing or
has become computable, fails the audit. Also reject unsafe or partial
declarations other than verified compiler-generated helpers, and axiom
dependencies beyond Lean's standard logical axioms.
Replay the safe declarations into an environment containing only external
imports, so cached library proofs are checked by the kernel again.
-/

open Lean Elab Command

private def isFiniteChainModule (name : Name) : Bool :=
  (`EconCSLib.Math.Probability.FiniteMarkovChain).isPrefixOf name ||
  name == `EconCSLib.Examples.FiniteMarkovChain ||
  name == `EconCSLib.Examples.ExtensiveGame.FiniteMarkovChain ||
  name == `EconCSLib.Examples.ExtensiveGame.FiniteMarkovChainSemantics

/-- Reviewed noncomputable declarations, each with the analytic module that
owns it. Each is a semantic object, such as a measure, built from computable
coefficients and tied to the executable layer by proved lemmas. -/
private def reviewedNoncomputable : List (Name × Name) :=
  [(`FiniteMarkovChain.Chain.firstHitMeasure,
    `EconCSLib.Math.Probability.FiniteMarkovChain.Semantics)]

elab "#audit_finite_chain" : command => do
  let env ← getEnv
  let executable ← liftIO <| importModules
    #[{ module := `EconCSLib.Math.Probability.FiniteMarkovChain }] {} 0
  for entry in executable.header.modules do
    if (`Mathlib.MeasureTheory).isPrefixOf entry.module ||
        (`EconCSLib.Examples).isPrefixOf entry.module ||
        entry.module == `EconCSLib.Math.Probability.FiniteMarkovChain.Semantics then
      throwError "Executable finite-chain import includes {entry.module}"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut owners : NameSet := {}
  let mut compilerHelpers := 0
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := (env.header.modules[index]!).module
      if isFiniteChainModule owner then
        owners := owners.insert owner
        if isNoncomputable env name && !reviewedNoncomputable.contains (name, owner) then
          throwError "Unreviewed noncomputable finite-chain declaration: {name}"
        if info.isUnsafe || info.isPartial then
          -- Lean 4.36 also emits an unsafe implementation for a kernel-safe
          -- constructor-index function. Require its inductive and the actual
          -- compiler mapping, not merely a name suffix.
          let safeName? := Compiler.isUnsafeRecName? name <|> (do
            let .str parent "_impl" := name | none
            let _ ← Lean.isCtorIdxCore? env parent
            if Compiler.getImplementedBy? env parent == some name then some parent else none)
          let some safeName := safeName?
            | throwError "Unsafe or partial finite-chain declaration: {name}"
          let safeInfo ← getConstInfo safeName
          -- A `partial def` has an opaque wrapper, not a total definition.
          unless (safeInfo matches .defnInfo _) &&
              !safeInfo.isUnsafe && !safeInfo.isPartial &&
              env.getModuleIdxFor? safeName == some index do
            throwError "Unsafe or partial finite-chain declaration: {safeName}"
          compilerHelpers := compilerHelpers + 1
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Forbidden finite-chain axiom dependency: {name} uses {axiomName}"
        declarations := declarations.insert name info
  for (name, owner) in reviewedNoncomputable do
    let some index := env.getModuleIdxFor? name
      | throwError "Missing reviewed noncomputable declaration: {name}"
    unless (env.header.modules[index]!).module == owner && isNoncomputable env name do
      throwError "Reviewed declaration {name} is not a noncomputable member of {owner}"
  for owner in [`EconCSLib.Math.Probability.FiniteMarkovChain,
      `EconCSLib.Math.Probability.FiniteMarkovChain.Semantics,
      `EconCSLib.Examples.FiniteMarkovChain,
      `EconCSLib.Examples.ExtensiveGame.FiniteMarkovChain,
      `EconCSLib.Examples.ExtensiveGame.FiniteMarkovChainSemantics] do
    unless owners.contains owner do
      throwError "Missing finite-chain declarations from {owner}"
  let imports := env.header.modules.filterMap fun entry =>
    if isFiniteChainModule entry.module then none
    else some ({ module := entry.module } : Import)
  let base ← liftIO <| importModules imports {} 0
  for (name, _) in declarations.toList do
    if base.contains name then
      throwError "The replay environment already contains {name}"
  let replayed ← liftIO <| base.toKernelEnv.replay declarations
  let mut checked := 0
  for (name, info) in declarations.toList do
    unless info.isUnsafe || info.isPartial do
      unless (replayed.find? name).isSome do
        throwError "Missing replayed declaration: {name}"
      checked := checked + 1
  unless checked + compilerHelpers == declarations.size do
    throwError "Inconsistent finite-chain replay counts"
  logInfo m!"FiniteMarkovChain: {declarations.size} declarations; \
    {reviewedNoncomputable.length} reviewed analytic noncomputable declarations; \
    standard axiom dependencies; kernel replay passed for \
    {checked} safe declarations \
    ({compilerHelpers} generated compiler helpers excluded from replay)."

#audit_finite_chain
