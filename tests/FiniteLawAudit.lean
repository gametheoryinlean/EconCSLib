/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.Math.Probability.FiniteLaw
import EconCSLib.Math.Probability.FiniteLaw.Measure
import Lean
import Lean.Replay
import Lean.Meta.Constructions.CtorIdx
import Lean.Compiler.ImplementedByAttr

/-!
# Finite-law computability and proof audit

Inspect all declarations owned by the finite-law import closure, including
the opt-in measure bridge,
private and generated declarations. Reject noncomputable definitions, unsafe
or partial declarations other than Lean-generated recursive and constructor-index
implementation helpers, and axiom dependencies beyond Lean's standard logical axioms.
Replay the safe declarations into an environment containing only external
imports, so cached library proofs are checked by the kernel again.
-/

open Lean Elab Command

private def isFiniteLawModule (name : Name) : Bool :=
  (`EconCSLib.Math.Probability.FiniteLaw).isPrefixOf name

elab "#audit_finite_law" : command => do
  let env ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut owners : NameSet := {}
  let mut compilerHelpers := 0
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := (env.header.modules[index]!).module
      if isFiniteLawModule owner then
        owners := owners.insert owner
        if isNoncomputable env name then
          throwError "Noncomputable finite-law declaration: {name}"
        if info.isUnsafe || info.isPartial then
          -- Lean 4.36 also emits an unsafe implementation for a kernel-safe
          -- constructor-index function. Require its inductive and the actual
          -- compiler mapping, not merely a name suffix.
          let safeName? := Compiler.isUnsafeRecName? name <|> (do
            let .str parent "_impl" := name | none
            let _ ← Lean.isCtorIdxCore? env parent
            if Compiler.getImplementedBy? env parent == some name then some parent else none)
          let some safeName := safeName?
            | throwError "Unsafe or partial finite-law declaration: {name}"
          let safeInfo ← getConstInfo safeName
          -- A `partial def` has an opaque wrapper, not a total definition.
          unless (safeInfo matches .defnInfo _) &&
              !safeInfo.isUnsafe && !safeInfo.isPartial &&
              env.getModuleIdxFor? safeName == some index do
            throwError "Unsafe or partial finite-law declaration: {safeName}"
          compilerHelpers := compilerHelpers + 1
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Forbidden finite-law axiom dependency: {name} uses {axiomName}"
        declarations := declarations.insert name info
  -- The aggregate only imports modules. Each implementation must contribute.
  for leaf in [`Core, `Product, `Conditioning, `Coupling, `DeferredSampling, `Measure] do
    unless owners.contains (`EconCSLib.Math.Probability.FiniteLaw ++ leaf) do
      throwError "Missing finite-law declarations from {leaf}"
  let imports := env.header.modules.filterMap fun entry =>
    if isFiniteLawModule entry.module then none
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
    throwError "Inconsistent finite-law replay counts"
  logInfo m!"FiniteLaw: {total} declarations; zero noncomputable declarations; \
    standard axiom dependencies; kernel replay passed for \
    {checked} safe declarations \
    ({compilerHelpers} generated compiler helpers excluded from replay; \
    {alreadyImported} identical external declarations already imported)."

#audit_finite_law
