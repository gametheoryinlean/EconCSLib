/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors

The axiom-cache initialization and private import technique are adapted from
LeanPool/lean-pool, python/lean_pool/quality.py at 8f8cc46fdf762fa4321869ca57151730d2d49e58.
-/
import Lean

/-!
# Audit compiled modules without executing project extensions

Inspect all declarations for option changes and unchecked dependencies, including
private auxiliaries. Check the transitive axiom closure of safe declarations.
The caller separately validates each open-answer source with the placeholder checker.
-/

open Lean Core

def initializeAxiomCache (env : Environment) : IO Environment := do
  -- collectAxioms needs its imported cache, but loadExts would also initialize
  -- project extensions. Initialize only Lean's own axiom-cache extension.
  let some ext := (← persistentEnvExtensionsRef.get).find? fun ext =>
      privateToUserName ext.name == `Lean.exportedAxiomsExt
    | throw <| IO.userError "Lean's exported axiom-cache extension is unavailable"
  let state := ext.toEnvExtension.getState (asyncMode := .sync) env
  let imported ← ext.addImportedFn state.importedEntries { env, opts := {} }
  return ext.toEnvExtension.setState (asyncMode := .sync) env
    { state with state := imported }

private def forbiddenOption (name : Name) : Bool :=
  (`linter).isPrefixOf name || (`trace).isPrefixOf name ||
    #[`maxRecDepth, `maxHeartbeats, `maxSynthPendingDepth, `warningAsError].contains name

private def optionLiteral (e : Expr) : Bool :=
  (e.find? fun x => (x.name?).any forbiddenOption).isSome

private def forbiddenDependency (name : Name) : Bool :=
  let stem := match name with | .str _ s => s | _ => ""
  name == `Lean.Declaration.axiomDecl ||
    (`Lean).isPrefixOf name &&
      ["withOptions", "modifyOptions", "withOptionsUnrestricted", "withSetOption",
       "withSetOptionByName", "withCurrHeartbeats", "withRecDepth",
       "withAtLeastMaxRecDepth"].contains stem ||
    ["ofReduceBool", "ofReduceNat", "ofReduceBoolEqTrue"].contains stem ||
    (stem.startsWith "set" &&
      [`Lean.Options, `Lean.KVMap, `Lean.Option].any (·.isPrefixOf name))

/-- The merged environment may keep a theorem over a same-named axiom
from another module. Check every original record before using a name-keyed
axiom cache. Identical copies of generated declarations are harmless. -/
private def checkModuleData (env : Environment) (modules : List Name) : IO Unit := do
  for owner in modules do
    let some idx := env.getModuleIdx? owner | throw <| IO.userError s!"Missing module {owner}"
    let data := env.header.moduleData[idx.toNat]!
    for dep in data.imports do
      if dep.module == `Mathlib then
        throw <| IO.userError s!"{owner}: direct import of Mathlib"
    for info in data.constants do
      unless env.find? info.name == some info do
        throw <| IO.userError s!"{owner}: conflicting module-local declaration {info.name}"

private def audit (env : Environment) (modules : List Name) : CoreM Unit := do
  let mut total := 0
  let mut checked := 0
  let mut holes := 0
  let mut bad := 0
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for (owner, data) in env.header.moduleNames.zip env.header.moduleData do
    unless modules.contains owner do continue
    let isOpen := (`EconCSLib.OpenProblem).isPrefixOf owner
    for info in data.constants do
      let name := info.name
      total := total + 1
      let deps := info.getUsedConstantsAsSet
      let direct := deps.contains `sorryAx
      let isAnswer := isOpen && direct && info matches .thmInfo _
      if isAnswer then holes := holes + 1
      if info matches .axiomInfo _ then
        IO.eprintln s!"{owner}: local axiom {name}"
        bad := bad + 1
      for dep in deps do
        -- An answer may use its own placeholder. The combined axiom set cannot
        -- distinguish that occurrence from one inherited through another theorem.
        if isAnswer && dep != `sorryAx then
          if (← collectAxioms dep).contains `sorryAx then
            IO.eprintln s!"{owner}: {name} depends on an unresolved declaration via {dep}"
            bad := bad + 1
        if forbiddenDependency dep || (dep == `sorryAx && !isAnswer) then
          IO.eprintln s!"{owner}: {name} uses {dep}"
          bad := bad + 1
      if optionLiteral info.type || (info.value? (allowOpaque := true)).any optionLiteral then
        IO.eprintln s!"{owner}: {name} contains a compiler option name"
        bad := bad + 1
      if info.isUnsafe then continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax || (ax == `sorryAx && isAnswer) do
          IO.eprintln s!"{owner}: {name} depends on {ax}"
          bad := bad + 1
      checked := checked + 1
  IO.println s!"Audited {total} declarations from {modules.length} modules, \
    {checked} axiom closures, {holes} open answers, {bad} violations."
  unless total > 0 && bad == 0 do throwError "Declaration audit failed"

def main (args : List String) : IO Unit := do
  let modules := args.map String.toName
  if modules.isEmpty then throw <| IO.userError "No modules to audit"
  Lean.initSearchPath (← Lean.findSysroot)
  let imports := modules.toArray.map fun module => ({ module } : Lean.Import)
  let env ← Lean.importModules imports {} (level := .private)
  checkModuleData env modules
  let env ← initializeAxiomCache env
  let _ ← CoreM.toIO (ctx := { fileName := "", fileMap := default })
    (s := { env }) (audit env modules)
