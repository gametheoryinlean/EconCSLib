/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite coordinates of the standard simplex

Mixed strategies and lotteries use total functions on finite types.
`simplexWeights.equiv` identifies their coordinate subtype with Mathlib's
`Convexity.StdSimplex`. This lets clients use coordinate sums and the
subspace topology while retaining Mathlib's finitely supported weights.
-/

@[expose] public section

open Convexity

/-- Nonnegative probability vectors of total weight one on a finite type. -/
def simplexWeights (R I : Type*) [Semiring R] [PartialOrder R] [Fintype I] :
    Set (I → R) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

namespace simplexWeights

variable {R I : Type*} [Semiring R] [PartialOrder R] [Fintype I]

/-- Read a probability vector as a function on its outcomes. -/
instance : FunLike (simplexWeights R I) I R where
  coe p := p.val
  coe_injective := Subtype.val_injective

@[simp] theorem nonneg (p : simplexWeights R I) (i : I) : 0 ≤ p i := p.2.1 i

@[simp] theorem sum_eq_one (p : simplexWeights R I) : ∑ i, p i = 1 := p.2.2

-- `simp` indexes projections and `FunLike` applications under distinct head symbols.
@[simp] theorem val_nonneg (p : simplexWeights R I) (i : I) : 0 ≤ p.val i := nonneg p i

@[simp] theorem sum_val_eq_one (p : simplexWeights R I) : ∑ i, p.val i = 1 := sum_eq_one p

/-- The coordinate view of a finitely supported probability vector. -/
def ofStdSimplex (p : StdSimplex R I) : simplexWeights R I :=
  ⟨p.weights, p.weights_nonneg, p.total_of_fintype⟩

/-- The finite-coordinate and finitely supported representations agree. -/
noncomputable def equiv : simplexWeights R I ≃ StdSimplex R I where
  toFun p :=
    { weights := Finsupp.equivFunOnFinite.symm p.val
      nonneg := fun i => by simp
      total := by simp [Finsupp.sum_fintype] }
  invFun := ofStdSimplex
  left_inv p := Subtype.ext (by simp [ofStdSimplex])
  right_inv p := StdSimplex.ext (by ext; simp [ofStdSimplex])

@[simp] theorem equiv_weights (p : simplexWeights R I) (i : I) :
    (equiv p).weights i = p i := by
  change (Finsupp.equivFunOnFinite.symm p.val) i = p.val i
  simp

/-- Every finite probability vector occurs as the weights of a simplex point. -/
theorem eq_range (R I : Type*) [Semiring R] [PartialOrder R] [Fintype I] :
    simplexWeights R I = Set.range (fun p : StdSimplex R I => (p.weights : I → R)) := by
  rw [StdSimplex.range_toFun_comp_weights]
  ext
  simp [simplexWeights]

@[simp] theorem le_one [IsStrictOrderedRing R] (p : simplexWeights R I) (i : I) : p i ≤ 1 := by
  simpa using (equiv p).weights_apply_le_one i

/-- The unit mass at one outcome is a finite probability vector. -/
theorem single_mem (R : Type*) [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    [DecidableEq I] (i : I) : Pi.single i 1 ∈ simplexWeights R I := by
  rw [eq_range]
  exact ⟨.single i, by ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]⟩

/-- A point mass witnesses nonemptiness whenever an outcome exists. -/
instance [IsStrictOrderedRing R] [Nonempty I] : Nonempty (simplexWeights R I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨ofStdSimplex (.single i)⟩

/-- Push probability weights forward along a map of finite outcome spaces. -/
theorem linearMap_mem {J : Type*} [Fintype J] [IsOrderedRing R] (f : I → J)
    {p : I → R} (hp : p ∈ simplexWeights R I) :
    FunOnFinite.linearMap R R f p ∈ simplexWeights R J := by
  classical
  refine ⟨fun j => ?_, ?_⟩
  · rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_nonneg fun i _ => hp.1 i
  · simp only [FunOnFinite.linearMap_apply_apply]
    exact (Finset.sum_fiberwise Finset.univ f p).trans hp.2

/-- Compute the pushforward by summing weights in each fiber. -/
def map {J : Type*} [Fintype J] [DecidableEq J] [IsOrderedRing R] (f : I → J)
    (p : simplexWeights R I) : simplexWeights R J :=
  ⟨fun j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), p i,
    fun _ => Finset.sum_nonneg fun i _ => p.2.1 i,
    (Finset.sum_fiberwise Finset.univ f p).trans p.2.2⟩

/-- The executable fiber sums agree with Mathlib's linear pushforward. -/
theorem map_val {J : Type*} [Fintype J] [DecidableEq J] [IsOrderedRing R] (f : I → J)
    (p : simplexWeights R I) : (map f p).val = FunOnFinite.linearMap R R f p.val := by
  funext j
  simp only [map, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp

/-- The coordinate simplex is closed under convex combinations. -/
theorem convex (R I : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype I] :
    Convex R (simplexWeights R I) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one] using hab

/-- Compactness in the product topology follows from Mathlib's compact simplex. -/
theorem isCompact (R I : Type*) [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactIccSpace R]
    [OrderClosedTopology R] [Fintype I] : IsCompact (simplexWeights R I) := by
  rw [eq_range]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights R I).continuous

/-- The coordinate simplex is closed in its ambient finite product. -/
theorem isClosed (R I : Type*) [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [OrderClosedTopology R] [Fintype I] :
    IsClosed (simplexWeights R I) := by
  rw [eq_range]
  exact (StdSimplex.isClosedEmbedding_toFun_comp_weights R I).isClosed_range

/-- Compactness of the subtype used for real mixed strategies. -/
instance : CompactSpace (simplexWeights ℝ I) := isCompact_iff_compactSpace.mp (isCompact ℝ I)

end simplexWeights
