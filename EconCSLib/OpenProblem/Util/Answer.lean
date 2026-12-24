/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public meta import Lean.Elab.InfoTree.Util
public meta import Lean.Elab.SyntheticMVars
public import EconCSLib.OpenProblem.Util.AnswerSyntax

import Batteries.Lean.Expr

/-!
# The `answer()` elaborator for EconCSLib open problems

This file provides syntax for marking answers in open-problem statements.

It is adapted from `FormalConjectures.Util.Answer` in
`google-deepmind/formal-conjectures`. EconCSLib keeps the mechanism opt-in under
`EconCSLib.OpenProblem` and uses the option `econcslib.answer`.

`answer(sorry)` is a marker for an unresolved mathematical answer. Replacing it
with a term is not the same as proving the problem: whether the supplied answer
is mathematically meaningful remains a human judgment.
-/

public meta section

namespace EconCSLib.OpenProblem

open Lean Elab Meta Term

/-- A type that captures the current setting for the `answer()` elaborator. -/
inductive AnswerSetting
  /-- Default mode: `answer(sorry)` defaults to `True` when `sorry` has type `Prop`. -/
  | alwaysTrue
  /-- Default mode for `answer(foo)`: postpone elaboration. -/
  | postpone
  /-- Elaborate `answer(foo)` by creating an auxiliary definition with value `foo`. -/
  | withAuxiliary
deriving Inhabited, ToJson, BEq

instance : ToString AnswerSetting where
  toString
    | .postpone => "postpone"
    | .withAuxiliary => "with_auxiliary"
    | .alwaysTrue => "always_true"

instance : KVMap.Value AnswerSetting where
  toDataValue := DataValue.ofString ∘ ToString.toString
  ofDataValue?
    | .ofString "postpone" => some .postpone
    | .ofString "with_auxiliary" => some .withAuxiliary
    | .ofString "always_true" => some .alwaysTrue
    | _ => none

/-- Select how the elaborator interprets an open problem's answer. -/
register_option econcslib.answer : AnswerSetting := {
  defValue := .alwaysTrue
  descr := "Modifies the behaviour of the EconCSLib open-problem answer() elaborator."
}

/-- Mark an expression so the answer extractor can find it. -/
def mkAnswerAnnotation (e : Expr) : Expr := mkAnnotation `answer e

/-- Find the first subexpression carrying the `answer` annotation,
returning the inner expression if found. -/
def findAnswerExpr (e : Expr) : Option Expr :=
  (e.find? fun
    | .mdata m _ => m.contains `answer
    | _ => false).map Expr.mdataExpr!

/-- Collect all subexpressions carrying the `answer` annotation,
returning the inner expressions. -/
def findAnswerExprs (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .mdata m inner =>
      go inner (if m.contains `answer then acc.push inner else acc)
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .proj _ _ e => go e acc
    | _ => acc

/-- Elaborate the submitted term and annotate the resulting expression. -/
def elabTermAndAnnotate (stx : TSyntax `term) (expectedType? : Option Expr)
    (postpone : Bool := false) :=
  mkAnswerAnnotation <$> do
    if postpone then
      postponeElabTerm (← `(by exact $stx)) expectedType?
    else
      elabTerm stx expectedType?

/-- Term elaborator for the `answer()` syntax in open-problem statements. -/
@[term_elab answer]
def answerElab : TermElab := fun stx expectedType? => do
  match stx with
  | `(answer($a:term)) =>
    match econcslib.answer.get (← getOptions) with
    | AnswerSetting.postpone => elabTermAndAnnotate a expectedType? true
    | .withAuxiliary =>
      let expr ← elabTermAndSynthesize a expectedType?
      let exprType ← (Meta.inferType expr) >>= instantiateMVars
      if exprType.hasExprMVar then throwPostpone
      let some declName := (← read).declName?
        | throwError "Failed to find the name of the declaration"
      let answerName : Name := declName.str "_answer"
      let levelParamNames : List Name := (collectLevelParams {} exprType).params.toList
      let answerAuxiliaryDecl : DefinitionVal := {
        name := answerName
        levelParams := levelParamNames
        type := exprType
        value := expr
        hints := .abbrev
        safety := .safe
      }
      addDecl (.defnDecl answerAuxiliaryDecl) true
      return mkAnswerAnnotation (.const answerName <| levelParamNames.map Level.param)
    | .alwaysTrue =>
      if expectedType? == some (Expr.sort .zero) && a == (← `(term| sorry)) then
        return .const `True []
      else
        elabTermAndAnnotate a expectedType? true
  | _ => Elab.throwUnsupportedSyntax

open InfoTree

/-- An answer term and the context in which it was elaborated. -/
structure AnswerInfo where
  /-- Elaboration context in which the answer was recorded. -/
  ctx : Elab.ContextInfo
  /-- Elaboration information for the annotated answer term. -/
  term : Elab.TermInfo

/-- Print an answer. -/
def AnswerInfo.format (a : AnswerInfo) : Elab.Term.TermElabM MessageData :=
  Meta.withMCtx a.ctx.mctx <| Meta.withLCtx a.term.lctx {} do
    let t ← Meta.inferType a.term.expr
    let m ← Meta.mkFreshExprMVar t
    addMessageContextFull m!"{a.term.expr} in context:{indentD m.mvarId!}"

/-- Collect the outermost answers in tree order. An answer inside another
answer belongs to its parent and should not be reported twice. -/
def getAnswers {m} [Monad m] (i : InfoTree) : m (Array AnswerInfo) := do
  -- A stand-alone node has no elaboration context to attach to an answer.
  unless i matches .context .. do return #[]
  let results ← i.visitM (m := m) (α := Array AnswerInfo)
    (preNode := fun _ info _ => pure <| !(isAnswer info))
    (postNode := fun ctx info _ children => do
      if let .ofTermInfo term := info then
        if term.elaborator == ``answerElab then return #[⟨ctx, term⟩]
      return (children.filterMap id).toArray.flatten)
  return results.getD #[]
where
  isAnswer : Info → Bool
    | .ofTermInfo term => term.elaborator == ``answerElab
    | _ => false

end EconCSLib.OpenProblem
