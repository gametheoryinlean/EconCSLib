/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import EconCSLib.OpenProblem.Util.Answer
meta import Lean.Elab.Command

/-!
# Answer traversal tests

Expressions retain all occurrences, including nested and shared annotations.
The information tree presents one entry for each outermost answer with its context.
-/

open Lean Elab EconCSLib.OpenProblem

run_cmd do
  let a := mkNatLit 1
  let b := mkNatLit 2
  let inner := mkAnswerAnnotation a
  let pair := mkApp (mkAnswerAnnotation inner) (mkAnswerAnnotation b)
  unless findAnswerExprs (mkApp pair inner) == #[inner, a, b, a] do
    throwError "Answer expressions lost order, nesting or multiplicity"
  let term := fun (name : Name) (e : Expr) =>
    Info.ofTermInfo { (default : TermInfo) with elaborator := name, expr := e }
  let nested := InfoTree.node (term ``answerElab b) {}
  let first := InfoTree.node (term ``answerElab a) (({} : PersistentArray _).push nested)
  let root := InfoTree.node (term `other a) ((({} : PersistentArray _).push first).push nested)
  unless (← getAnswers root).isEmpty do
    throwError "An answer needs an elaboration context"
  let ctx : CommandContextInfo := { env := ← getEnv, fileMap := ← getFileMap, ngen := {} }
  let tree := InfoTree.context (.commandCtx ctx) (.context (.parentDeclCtx `sample) root)
  let found ← getAnswers tree
  unless found.map (·.term.expr) == #[a, b] && found.all (·.ctx.parentDecl? == some `sample) do
    throwError "Expected only the two outermost answers, in order, with their parent context"
