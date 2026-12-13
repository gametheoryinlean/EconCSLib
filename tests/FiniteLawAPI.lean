/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import EconCSLib.Math.Probability.FiniteLaw
import Lean.Elab.Command

/-!
# Public finite probability operations

Exercise the recommended aggregate from a client with independent universes.
Explicit applications check how callers supply type and instance parameters.
-/

run_cmd do
  let env ← Lean.getEnv
  for entry in env.header.modules do
    if entry.module == `EconCSLib.Math.Probability.FiniteLaw.Measure ||
        (`EconCSLib.GameTheory).isPrefixOf entry.module ||
        (`EconCSLib.Examples).isPrefixOf entry.module ||
        (`EconCSLib.OpenProblem).isPrefixOf entry.module then
      throwError "Unexpected finite-law dependency {entry.module}"

universe u v

variable {α : Type u} {β : Type v}

example : α → FiniteLaw α := @FiniteLaw.pure.{u} α
example : (α → β) → FiniteLaw α → FiniteLaw β := @FiniteLaw.map.{u,v} α β
example : FiniteLaw α → (α → FiniteLaw β) → FiniteLaw β := @FiniteLaw.bind.{u,v} α β
example : FiniteLaw α → FiniteLaw α → Prop := @FiniteLaw.Equivalent.{u} α
example : FiniteLaw α → (α → Bool) → ℚ≥0 := @FiniteLaw.eventMass.{u} α
example [d : DecidableEq α] : FiniteLaw α → α → ℚ≥0 := @FiniteLaw.mass.{u} α d
example : FiniteLaw α → (α → ℚ) → ℚ := @FiniteLaw.expectRat.{u} α
example : List (α × ℚ≥0) → Option (FiniteLaw α) := @FiniteLaw.normalize?.{u} α
example : FiniteLaw α → (α → Bool) → Option (FiniteLaw α) := @FiniteLaw.condition?.{u} α
example {σ : Sort v} [d : DecidableEq σ] :
    FiniteLaw α → (α → σ) → σ → Option (FiniteLaw α) :=
  @FiniteLaw.conditionOnFiber.{v,u} σ α d
example : FiniteLaw α → FiniteLaw β → FiniteLaw (α × β) :=
  @FiniteLaw.independentPair.{u,v} α β
example {I : Type v} [f : Fintype I] [o : LinearOrder I] {X : I → Type u} :
    ((i : I) → FiniteLaw (X i)) → FiniteLaw ((i : I) → X i) :=
  @FiniteLaw.fintypePi.{u,v} I f o X
example : (α → β → Prop) → FiniteLaw α → FiniteLaw β → Type (max u v) :=
  @FiniteLaw.RelCoupling.{u,v} α β

-- Record construction and projections are part of the supported interface.
example (law : FiniteLaw α) : FiniteLaw α where
  atoms := law.atoms
  normalized := law.normalized

example {R : α → β → Prop} {p : FiniteLaw α} {q : FiniteLaw β}
    (c : FiniteLaw.RelCoupling R p q) : FiniteLaw.RelCoupling R p q where
  joint := c.joint
  leftEquivalent := c.leftEquivalent
  rightEquivalent := c.rightEquivalent
  leftPositive := c.leftPositive
  rightPositive := c.rightPositive

-- The support theorem also applies to functions, with no equality decision supplied.
example {p q : FiniteLaw (α → β)} (h : p.Equivalent q) (f : α → β) :
    p.HasPositiveAtom f ↔ q.HasPositiveAtom f :=
  h.hasPositiveAtom_iff f

-- The target type precedes the source type in this theorem.
example [d : DecidableEq β] (law : FiniteLaw α) (next : α → FiniteLaw β) (target : β) :
    (law.bind next).mass target =
      (law.atoms.map fun atom => atom.2 * (next atom.1).mass target).sum :=
  @FiniteLaw.mass_bind.{v,u} β α d law next target
