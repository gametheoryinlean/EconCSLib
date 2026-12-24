/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import EconCSLib

/-!
# Clients of the v4.36 style migration

Exercise positional arguments, inferred instances and the defining equations used
by downstream developments. Keep the strategy types free of decidable equality.
-/

section Nash

open StrategicGame

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ) [Fintype N]
  [∀ i, Fintype (G.strategy i)]

example (σ : MixedS G) :
    @mixedNashEquilibrium N _ G _ _ σ ↔
      ∀ i (τ : simplexWeights ℝ (G.strategy i)),
        evaluateAtMixed G i (Function.update σ i τ) ≤ evaluateAtMixed G i σ :=
  Iff.rfl

example [∀ i, Inhabited (G.strategy i)] [Inhabited N] :
    ∃ σ : MixedS G, mixedNashEquilibrium G σ :=
  exists_mixed_nash_equilibrium_finite G

end Nash

section Coalitions

variable {N U : Type*} [DecidableEq N] [add : AddCommMonoid U] (G : CoalitionalGame N U)

example [Fintype N] (x : N → U) :
    G.IsEfficient x ↔ ∑ i, x i = G.v Finset.univ := Iff.rfl

example : G.IsAdditive ↔ ∀ S : Finset N, G.v S = ∑ i ∈ S, G.v {i} := Iff.rfl

example [le : LE U] (x : N → U) :
    @CoalitionalGame.IsIndividuallyRational N _ U _ G _ x ↔ ∀ i : N, x i ≥ G.v {i} :=
  Iff.rfl

example [Fintype N] [le : LE U] (x : N → U) :
    G.IsImputation x ↔ G.IsEfficient x ∧ G.IsIndividuallyRational x := Iff.rfl

end Coalitions

example {U ι : Type*} (G : ExtensiveGame ι U) (root : G.State) :
    (@ExtensiveGame.reachableSubgameAt U ι G root).init.val = root := rfl

open scoped Classical in
example {I T : Type*} [orders : IndexedLOrder I T] {σ : Finset T} {C : Finset I}
    (dom : orders.isDominant σ C) (hne : σ.Nonempty) :
    σ = C.image (IndexedLOrder.mini hne) :=
  IndexedLOrder.keylemma_of_dominant dom hne

section Trees

variable {N U : Type*} (g : GameTree N U)

example : StochasticGameTree.ofGameTree (tree := g) = StochasticGameTree.ofGameTree g := rfl

example [TotalPreorder U] : ∃ σ, GameTree.IsStandardSubgamePerfect σ g :=
  GameTree.Kuhn_exists_standardSPE g

example [TotalPreorder U] : ∃ σ, GameTree.IsSubgamePerfectOn σ g :=
  GameTree.Kuhn_exists_SPE_on g

end Trees

-- Preserve named arguments even when a vector supplies only the index and scalar types.
example (rhs : Bool → ℚ) : EconCSLib.LinearAlgebra.farkasAugB (b := rhs) (.inr true) = 1 :=
  rfl

example (A : MatrixGame Bool Bool ℚ) (x y : simplexWeights ℚ Bool) :
    0 ≤ A.dualityGap x y := A.dualityGap_nonneg x y
