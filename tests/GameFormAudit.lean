/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.GameForm
import EconCSLib.GameTheory.GameForm.LimitNash
import EconCSLib.Math.Probability.Effective.Analytic
import EconCSLib.Examples.GameForm
import EconCSLib.Examples.GameForm.LimitBoundary
import Lean
import Lean.Replay
import Lean.Meta.Constructions.CtorIdx
import Lean.Compiler.ImplementedByAttr

/-!
# Game-form computability and proof audit

Audit the game forms, effective probability queries and interval unions.
Include both examples, analytic modules and generated declarations. Executable
modules and examples must contain no noncomputable declaration; analytic
leaves may contain only the reviewed declarations in `reviewedNoncomputable`,
and a listed declaration that is missing or computable also fails. Reject unsafe
or partial declarations other than Lean-generated recursive and constructor-index
implementation helpers, and axiom dependencies beyond Lean's standard logical axioms.
Replay the safe declarations into an environment containing only external
imports, so cached library proofs are checked by the kernel again.
-/

open Lean Elab Command

private def auditedModule (name : Name) : Bool :=
  (`EconCSLib.Math.Probability.Effective).isPrefixOf name ||
  (`EconCSLib.Math.Probability.RationalIntervalUnion).isPrefixOf name ||
  (`EconCSLib.GameTheory.GameForm).isPrefixOf name ||
  name == `EconCSLib.Examples.GameForm ||
  name == `EconCSLib.Examples.GameForm.LimitBoundary

/-- Reviewed noncomputable declarations, each with the analytic module that
owns it. Each is a semantic object built from executable data and tied to
the executable layer by proved lemmas. -/
private def reviewedNoncomputable : List (Name × Name) :=
  [(`EffectiveProbability.SimpleObservable.denote,
    `EconCSLib.Math.Probability.Effective.Semantics)]

elab "#audit_game_form" : command => do
  let env ← getEnv
  let basic ← liftIO <| importModules #[{ module := `EconCSLib.GameTheory.GameForm.Basic }] {} 0
  for entry in basic.header.modules do
    if (`EconCSLib.GameTheory.StrategicGame).isPrefixOf entry.module then
      throwError "Deterministic core imports {entry.module}"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut compilerHelpers := 0
  let mut owners : Std.HashSet Name := {}
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := (env.header.modules[index]!).module
      if auditedModule owner then
        owners := owners.insert owner
        if isNoncomputable env name && !reviewedNoncomputable.contains (name, owner) then
          throwError "Unreviewed noncomputable game-form declaration: {name}"
        if info.isUnsafe || info.isPartial then
          -- Lean 4.36 also emits an unsafe implementation for a kernel-safe
          -- constructor-index function. Require its inductive and the actual
          -- compiler mapping, not merely a name suffix.
          let safeName? := Compiler.isUnsafeRecName? name <|> (do
            let .str parent "_impl" := name | none
            let _ ← Lean.isCtorIdxCore? env parent
            if Compiler.getImplementedBy? env parent == some name then some parent else none)
          let some safeName := safeName?
            | throwError "Unsafe or partial game-form declaration: {name}"
          let safeInfo ← getConstInfo safeName
          -- A `partial def` has an opaque wrapper, not a total definition.
          unless (safeInfo matches .defnInfo _) &&
              !safeInfo.isUnsafe && !safeInfo.isPartial &&
              env.getModuleIdxFor? safeName == some index do
            throwError "Unsafe or partial game-form declaration: {safeName}"
          compilerHelpers := compilerHelpers + 1
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Forbidden game-form axiom dependency: {name} uses {axiomName}"
        declarations := declarations.insert name info
  for (name, owner) in reviewedNoncomputable do
    let some index := env.getModuleIdxFor? name
      | throwError "Missing reviewed noncomputable declaration: {name}"
    unless (env.header.modules[index]!).module == owner && isNoncomputable env name do
      throwError "Reviewed declaration {name} is not a noncomputable member of {owner}"
  for name in [`EconCSLib.Examples.GameForm,
      `EconCSLib.Examples.GameForm.LimitBoundary,
      `EconCSLib.GameTheory.GameForm.Basic,
      `EconCSLib.GameTheory.GameForm.Strategic,
      `EconCSLib.GameTheory.GameForm.Law, `EconCSLib.GameTheory.GameForm.Distribution,
      `EconCSLib.GameTheory.GameForm.Continuation.Core,
      `EconCSLib.GameTheory.GameForm.Continuation.Iso,
      `EconCSLib.GameTheory.GameForm.Continuation.Simulation,
      `EconCSLib.GameTheory.GameForm.IndexedContinuation, `EconCSLib.GameTheory.GameForm.LimitNash,
      `EconCSLib.Math.Probability.Effective.Core,
      `EconCSLib.Math.Probability.Effective.Enclosure,
      `EconCSLib.Math.Probability.Effective.Semantics,
      `EconCSLib.Math.Probability.RationalIntervalUnion,
      `EconCSLib.Math.Probability.Effective.Uniform,
      `EconCSLib.Math.Probability.Effective.UniformSemantics,
      `EconCSLib.Math.Probability.RationalIntervalUnion.Volume] do
    unless owners.contains name do
      throwError "No declarations audited for {name}"
  let imports := env.header.modules.filterMap fun entry =>
    if auditedModule entry.module then none
    else some ({ module := entry.module } : Import)
  let base ← liftIO <| importModules imports {} 0
  -- On 4.36, importing the analytic dependencies can recreate an external
  -- congruence declaration that was attributed to a local module. Do not
  -- replay it twice, but require exact ConstantInfo equality; a conflicting
  -- declaration is an audit failure, not an allowed collision.
  let total := declarations.size
  let mut alreadyImported : Nat := 0
  for (name, info) in declarations.toList do
    if let some existing := base.find? name then
      unless existing == info && !info.isUnsafe && !info.isPartial do
        throwError "Conflicting replay declaration: {name}"
      declarations := declarations.erase name
      alreadyImported := alreadyImported + 1
  let replayed ← liftIO <| base.toKernelEnv.replay declarations
  let mut checked := 0
  for (name, info) in declarations.toList do
    unless info.isUnsafe || info.isPartial do
      unless (replayed.find? name).isSome do
        throwError "Missing replayed declaration: {name}"
      checked := checked + 1
  unless checked + compilerHelpers + alreadyImported == total do
    throwError "Inconsistent game-form replay counts"
  logInfo m!"GameFormAndProbability: {total} declarations; \
    {reviewedNoncomputable.length} reviewed analytic noncomputable declarations; \
    standard axiom dependencies; kernel replay passed for \
    {checked} safe declarations \
    ({compilerHelpers} generated compiler helpers excluded from replay; \
    {alreadyImported} identical external declarations already imported)."

#audit_game_form
