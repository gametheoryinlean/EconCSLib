/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean
import Lean.Replay
import Lean.Meta.Constructions.CtorIdx
import Lean.Compiler.ImplementedByAttr

/-!
# Contracts and proof dependencies for extensive games

The driver prepends imports of all audited modules, then invokes `audit`.
This file deliberately uses a non-module client so private declarations are
available for axiom checking and kernel replay.
-/

open Lean Elab Command

namespace EfgAudit

/-- Imported modules are topologically ordered. Traverse the actual olean
imports, so comments, aliases and the spelling of import commands do not matter. -/
def checkBoundary (root : Name) (forbidden : List Name) (required : List Name := []) :
    CommandElabM Unit := do
  let env ← getEnv
  unless (env.getModuleIdx? root).isSome do throwError "Missing import {root}"
  let mut visited : NameSet := ({} : NameSet).insert root
  for i in [:env.header.modules.size] do
    let j := env.header.modules.size - 1 - i
    let m := env.header.modules[j]!.module
    if visited.contains m then
      if forbidden.any (·.isPrefixOf m) then throwError "{root} imports {m}"
      for imp in env.header.moduleData[j]!.imports do
        visited := visited.insert imp.module
  for m in required do
    unless visited.contains m do throwError "{root} no longer imports {m}"

/-- The finite execution facade keeps relation, objective and real simplex
interfaces behind their own imports, including indirect dependencies. -/
def checkFiniteExecutionBoundary : CommandElabM Unit :=
  checkBoundary `EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite
    [`EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory,
     `EconCSLib.GameTheory.ExtensiveGame.Execution.Objective,
     `EconCSLib.GameTheory.ExtensiveGame.BehaviorStrategy,
     `EconCSLib.GameTheory.ExtensiveGame.Relations,
     `EconCSLib.GameTheory.ExtensiveGame.Simulation,
     `EconCSLib.Examples, `EconCSLib.OpenProblem]

/-- Select every chain module imported in the isolated chain environment.
The fixed implementation witnesses are a minimum, not the replay boundary. -/
def finiteChainModules (env : Environment) : List Name :=
  env.header.moduleNames.toList.filter fun name =>
    (`EconCSLib.Math.Probability.FiniteMarkovChain).isPrefixOf name ||
      [`EconCSLib.Examples.FiniteMarkovChain,
       `EconCSLib.Examples.ExtensiveGame.FiniteMarkovChain,
       `EconCSLib.Examples.ExtensiveGame.FiniteMarkovChainSemantics].contains name

/-- The constructor-index helper must be wired to its safe definition.
A partial definition with an opaque wrapper does not qualify. -/
private def compilerHelper (env : Environment) (name : Name) : Bool := Id.run do
  let safeName? := Compiler.isUnsafeRecName? name <|> (do
    let .str parent "_impl" := name | none
    let _ ← Lean.isCtorIdxCore? env parent
    if Compiler.getImplementedBy? env parent == some name then some parent else none)
  let some safeName := safeName? | return false
  let some safe := env.find? safeName | return false
  return (safe matches .defnInfo _) && !safe.isUnsafe && !safe.isPartial &&
    env.getModuleIdxFor? name == env.getModuleIdxFor? safeName

/-- Inspect every constant owned by a selected module, including compiler
helpers. FiniteLaw also has an absolute ban on noncomputable declarations. -/
def checkDeclaration (owner : Name) (info : ConstantInfo) : CommandElabM Unit := do
  let env ← getEnv
  if (`EconCSLib.Math.Probability.FiniteLaw).isPrefixOf owner && isNoncomputable env info.name then
    throwError "Noncomputable finite-law declaration: {info.name}"
  -- Kernel replay alone does not check a compiler substitution. Lean generates
  -- one such mapping for each constructor index, to its own unsafe helper.
  if let some impl := Compiler.getImplementedBy? env info.name then
    unless impl == info.name.str "_impl" && (env.find? impl).any (·.isUnsafe) &&
        compilerHelper env impl do
      throwError "Unreviewed implemented_by mapping: {info.name} uses {impl}"
  if (info.isUnsafe || info.isPartial) && !compilerHelper env info.name then
    throwError "Unsafe or partial declaration: {info.name}"
  for ax in ← collectAxioms info.name do
    unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
      throwError "Forbidden axiom dependency: {info.name} uses {ax}"

/-- An aggregate can legitimately own no declarations. Require at least one
from each of the implementation modules covered by the original replay tests. -/
def checkOwners (seen : NameSet) (required : List Name) : CommandElabM Unit := do
  for m in required do
    unless seen.contains m do throwError "No declarations audited for {m}"

/-- Replay in an environment without audited modules. Do not let an import of
a dependent module silently turn a replay check into a name lookup. -/
private def replay (modules : NameSet) (decls : Std.HashMap Name ConstantInfo)
    (strict : Bool) :
    CommandElabM Unit := do
  let env ← getEnv
  let imports := env.header.modules.filterMap fun entry =>
    if modules.contains entry.module || entry.module == `EconCSLib then none
    else some ({ module := entry.module } : Import)
  let base ← liftIO <| importModules imports {} 0
  for m in base.header.modules do
    if modules.contains m.module then throwError "Replay base already imports {m.module}"
  -- Lean can recreate an external congruence lemma when loading dependencies.
  -- Accept this only for an identical safe declaration.
  let mut pending := decls
  for (name, info) in decls.toList do
    if let some old := base.find? name then
      if strict then throwError "Replay base already contains {name}"
      unless old == info && !info.isUnsafe && !info.isPartial do
        throwError "Conflicting replay declaration: {name}"
      pending := pending.erase name
  let checked ← liftIO <| base.toKernelEnv.replay pending
  let mut helpers := 0
  for (name, info) in pending.toList do
    if info.isUnsafe || info.isPartial then
      helpers := helpers + 1
    else unless (checked.find? name).isSome do
      throwError "Missing replayed declaration: {name}"
  liftIO <| IO.println s!"Replayed {pending.size - helpers} safe declarations, \
    {helpers} generated helpers and {decls.size - pending.size} identical imports excluded."

/-- Record kernel types with explicit binders. Drop source-position metadata
and generated macro scopes, which can change after an unrelated edit. -/
private def render : Expr → String
  | .forallE n t b bi => s!"(forall {binder n bi} : {render t}, {render b})"
  | .lam n t b bi => s!"(fun {binder n bi} : {render t} => {render b})"
  | .letE n t v b _ => s!"(let {n.eraseMacroScopes} : {render t} := {render v} in {render b})"
  | .app f x => s!"({render f} {render x})"
  | .mdata _ e => render e
  | .proj n i e => s!"({n}.{i} {render e})"
  | e => toString e
where
  binder (n : Name) (bi : BinderInfo) : String :=
    let x := toString n.eraseMacroScopes
    match bi with
    | .default => x
    | .implicit => "{" ++ x ++ "}"
    | .strictImplicit => "⦃" ++ x ++ "⦄"
    | .instImplicit => "[" ++ x ++ "]"

/-- Fingerprint a reviewed name independently of its module's lifecycle. -/
def signature (name : Name) : CommandElabM Json := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? name | throwError "Missing API declaration {name}"
  let info ← getConstInfo name
  let mut attrs := #[]
  if isProtected env name then attrs := attrs.push "protected"
  if isClass env name then attrs := attrs.push "class"
  if isNoncomputable env name then attrs := attrs.push "noncomputable"
  if let some priority ← liftCoreM <| Meta.getInstancePriority? name then
    attrs := attrs.push s!"instance {priority}"
  let simp ← liftCoreM Meta.getSimpTheorems
  if simp.isDeclToUnfold name || simp.toUnfoldThms.contains name then
    attrs := attrs.push "simp-unfold"
  -- Origin equality ignores the pre/post bit. Read it from the stored entry.
  for inv in [true, false] do
    if let some (.decl _ post _) := simp.lemmaNames.find? (.decl name true inv) then
      attrs := attrs.push s!"simp post={post} inv={inv}"
  let kind := match info with
    | .defnInfo _ => "def " ++ (getReducibilityStatusCore env name).toAttrString
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | _ => "other"
  -- Lean can renumber generated universes when unrelated imports change.
  -- Rename them in binder order. Keep explicit and mixed parameter lists
  -- unchanged and preserve every universe occurrence in the type.
  let autoLevels := info.levelParams.all fun u =>
    let s := u.toString
    s.startsWith "u_" && (s.drop 2).toString.toNat?.isSome
  let params := if autoLevels then
    (List.range info.levelParams.length).map fun i => Name.mkSimple s!"u_{i+1}"
    else info.levelParams
  let ty := info.type.instantiateLevelParams info.levelParams (params.map mkLevelParam)
  return Json.mkObj [
    ("owner", toJson (toString env.header.modules[idx]!.module)),
    ("kind", toJson kind), ("attributes", toJson attrs),
    ("universes", toJson (params.map toString)), ("type", toJson (render ty))]

/-- Write one record for each requested name, only after proof checks pass. -/
def audit (modules required names : List Name) (strict := false) : CommandElabM Unit := do
  let env ← getEnv
  let owners := modules.foldl (fun (s : NameSet) m => s.insert m) {}
  let mut seen : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for owner in modules do
    let some idx := env.getModuleIdx? owner | throwError "Missing audited module {owner}"
    -- The merged environment can prefer a theorem over a later axiom of
    -- the same name. Inspect the actual olean record first. A cached axiom
    -- closure from another owner is sound here only for an identical body.
    for info in env.header.moduleData[idx.toNat]!.constants do
      let name := info.name
      if info matches .axiomInfo _ then
        throwError "Axiom declaration: {owner} defines {name}"
      unless env.find? name == some info do
        throwError "Conflicting module-local declaration: {name}"
      checkDeclaration owner info
      if env.getModuleIdxFor? name == some idx then seen := seen.insert owner
      decls := decls.insert name info
  checkOwners seen required
  replay owners decls strict
  for name in names do
    let sig ← signature name
    liftIO <| IO.println s!"EFG_API\t{name}\t{sig.compress}"
  liftIO <| IO.println s!"EFG_OK\t{modules.length}\t{decls.size}\t{names.length}"

end EfgAudit
