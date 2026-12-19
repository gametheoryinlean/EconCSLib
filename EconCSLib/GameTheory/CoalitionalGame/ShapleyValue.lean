/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import EconCSLib.GameTheory.CoalitionalGame.Core

/-!
# EconCSLib.GameTheory.CoalitionalGame.ShapleyValue

The Shapley value: the unique single-valued solution concept satisfying
efficiency, symmetry, the null player property, and additivity.

## Main definitions

* `marginalContrib` — player `i`'s marginal contribution to a coalition `S`
* `shapleyWeight` — combinatorial weight `|S|!(|N|-|S|-1)!/|N|!` [MSZ 18.17]
* `shapleyValue` — the Shapley value of each player [MSZ 18.14]
* Axioms: `SatisfiesEfficiency`, `SatisfiesSymmetry`, `SatisfiesNullPlayer`, `SatisfiesAdditivity`

## Main results

* `sum_filter_not_mem_eq_sum_mem_erase` — reindexing sums over `i ∉ S` to sums over `i ∈ T`
* `sum_filter_not_mem_comm` — swapping player and coalition sums over `i ∉ S`
* `sum_shapleyValue` — the Shapley value sums to `v(N)` [MSZ 18.18]
* `shapleyValue_isEfficient` — `G.shapleyValue` is an efficient payoff vector [MSZ 18.18]
* `shapleyValue_satisfiesEfficiency` — `shapleyValue` satisfies efficiency [MSZ 18.18]
* `marginalContrib_mono_of_isConvex` — increasing marginal contributions under inclusion
* `shapleyValue_mem_core_of_isConvex` — core membership in convex games [MSZ 18.32]
* `core_nonempty_of_isConvex` — a convex game's core is nonempty [MSZ 17.55]

## References

* [MSZ] Chapters 17 and 18
-/

@[expose] public section

open Finset BigOperators

namespace CoalitionalGame

-- The Shapley value requires real-valued payoffs (ℝ-division, factorial arithmetic)
-- and a finite player set.
variable {N : Type*} [DecidableEq N] [Fintype N]
variable (G : CoalitionalGame N ℝ)

/-! ### Marginal contribution -/

/-- The marginal contribution of player `i` to coalition `S` (where `i ∉ S`). -/
def marginalContrib (i : N) (S : Finset N) : ℝ :=
  G.v (insert i S) - G.v S

/-- Two players are symmetric if swapping them doesn't change any coalition's worth. -/
def AreSymmetric (i j : N) : Prop :=
  ∀ S : Finset N, i ∉ S → j ∉ S → G.v (insert i S) = G.v (insert j S)

/-- A player is a null player if they add nothing to any coalition. [MSZ 18.6] -/
def IsNullPlayer (i : N) : Prop :=
  ∀ S : Finset N, i ∉ S → G.v (insert i S) = G.v S

/-! ### Shapley value -/

/-- The combinatorial Shapley weight `k! · (n - k - 1)! / n!` for a predecessor coalition of size
    `k` in an `n`-player game. [MSZ 18.17] -/
noncomputable def shapleyWeight (n k : ℕ) : ℝ :=
  (Nat.factorial k * Nat.factorial (n - k - 1) : ℝ) / Nat.factorial n

/-- The Shapley value of player `i`. [MSZ 18.14, 18.17]

    `φᵢ(v) = ∑_{S ⊆ N\{i}} |S|!(|N|-|S|-1)!/|N|! · (v(S∪{i}) - v(S))` -/
noncomputable def shapleyValue (i : N) : ℝ :=
  ∑ S ∈ Finset.univ.filter (i ∉ ·),
    (Nat.factorial S.card * Nat.factorial (Fintype.card N - S.card - 1) : ℝ)
      / Nat.factorial (Fintype.card N)
      * G.marginalContrib i S

theorem shapleyValue_eq_sum_weight (i : N) :
    G.shapleyValue i =
      ∑ S ∈ Finset.univ.filter (i ∉ ·),
        shapleyWeight (Fintype.card N) S.card * G.marginalContrib i S :=
  rfl

/-! ### Axioms for solution concepts -/

/-- A solution concept `φ` satisfies efficiency if payoffs sum to `v(N)`. [MSZ 18.2] -/
def SatisfiesEfficiency (φ : CoalitionalGame N ℝ → N → ℝ) : Prop :=
  ∀ G : CoalitionalGame N ℝ, ∑ i : N, φ G i = G.v Finset.univ

/-- A solution concept satisfies symmetry. [MSZ 18.4] -/
def SatisfiesSymmetry (φ : CoalitionalGame N ℝ → N → ℝ) : Prop :=
  ∀ (G : CoalitionalGame N ℝ) (i j : N), G.AreSymmetric i j → φ G i = φ G j

/-- A solution concept satisfies the null player property. [MSZ 18.7] -/
def SatisfiesNullPlayer (φ : CoalitionalGame N ℝ → N → ℝ) : Prop :=
  ∀ (G : CoalitionalGame N ℝ) (i : N), G.IsNullPlayer i → φ G i = 0

/-- A solution concept satisfies additivity. [MSZ 18.8] -/
def SatisfiesAdditivity (φ : CoalitionalGame N ℝ → N → ℝ) : Prop :=
  ∀ (G H : CoalitionalGame N ℝ) (i : N),
    φ ⟨fun S => G.v S + H.v S, by simp [G.empty_zero, H.empty_zero]⟩ i = φ G i + φ H i

/-! ### Finite coalition-sum lemmas and efficiency -/

/-- Reindex a double sum over pairs `(i, S)` with `i ∉ S` to pairs `(T, i)` with `i ∈ T`
    via the bijection `S ↦ insert i S`, `T ↦ T.erase i`. -/
theorem sum_filter_not_mem_eq_sum_mem_erase {M : Type*} [AddCommMonoid M]
    (f : N → Finset N → M) :
    ∑ i : N, ∑ S ∈ Finset.univ.filter (i ∉ ·), f i S =
      ∑ T : Finset N, ∑ i ∈ T, f i (T.erase i) := by
  calc
    ∑ i : N, ∑ S ∈ Finset.univ.filter (i ∉ ·), f i S
        = ∑ i : N, ∑ T ∈ (Finset.univ : Finset (Finset N)).filter (i ∈ ·), f i (T.erase i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_nbij' (fun S => insert i S) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact Finset.mem_insert_self i S
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
            exact Finset.notMem_erase i T
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            exact Finset.erase_insert hS
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            exact Finset.insert_erase hT
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            rw [Finset.erase_insert hS]
    _ = ∑ T : Finset N, ∑ i ∈ T, f i (T.erase i) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Swap the order of summation in a double sum over players `i` and coalitions `S` with `i ∉ S`. -/
theorem sum_filter_not_mem_comm {M : Type*} [AddCommMonoid M]
    (f : N → Finset N → M) :
    ∑ i : N, ∑ S ∈ Finset.univ.filter (i ∉ ·), f i S =
      ∑ S : Finset N, ∑ i ∈ Finset.univ \ S, f i S := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

private theorem card_mul_shapleyWeight_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * shapleyWeight n (k - 1) =
      (Nat.factorial k * Nat.factorial (n - k) : ℝ) / Nat.factorial n := by
  have hk_ne : k ≠ 0 := by omega
  have hsub : n - (k - 1) - 1 = n - k := by omega
  have hfac : (k : ℝ) * (Nat.factorial (k - 1) : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hk_ne
  unfold shapleyWeight
  rw [hsub, mul_div_assoc', ← mul_assoc, hfac]

private theorem sub_card_mul_shapleyWeight {n k : ℕ} (hkn : k < n) :
    ((n - k : ℕ) : ℝ) * shapleyWeight n k =
      (Nat.factorial k * Nat.factorial (n - k) : ℝ) / Nat.factorial n := by
  have hsub_ne : n - k ≠ 0 := by omega
  have hfac : ((n - k : ℕ) : ℝ) * (Nat.factorial (n - k - 1) : ℝ) =
      (Nat.factorial (n - k) : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hsub_ne
  unfold shapleyWeight
  rw [mul_div_assoc', mul_left_comm, hfac]

/-- The Shapley value distributes the worth of the grand coalition. [MSZ 18.18] -/
theorem sum_shapleyValue : ∑ i : N, G.shapleyValue i = G.v Finset.univ := by
  by_cases hN : Nonempty N
  · have hpos : ∑ i : N, ∑ S ∈ Finset.univ.filter (i ∉ ·),
        shapleyWeight (Fintype.card N) S.card * G.v (insert i S) =
        ∑ T : Finset N,
          (T.card : ℝ) * shapleyWeight (Fintype.card N) (T.card - 1) * G.v T := by
      rw [sum_filter_not_mem_eq_sum_mem_erase]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hinner : ∑ i ∈ T,
          shapleyWeight (Fintype.card N) (T.erase i).card * G.v (insert i (T.erase i)) =
          ∑ _i ∈ T, shapleyWeight (Fintype.card N) (T.card - 1) * G.v T := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.card_erase_of_mem hi, Finset.insert_erase hi]
      rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hneg : ∑ i : N, ∑ S ∈ Finset.univ.filter (i ∉ ·),
        shapleyWeight (Fintype.card N) S.card * G.v S =
        ∑ T : Finset N,
          ((Fintype.card N - T.card : ℕ) : ℝ) * shapleyWeight (Fintype.card N) T.card * G.v T := by
      rw [sum_filter_not_mem_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        nsmul_eq_mul, mul_assoc]
    have hexpand : ∑ i : N, G.shapleyValue i =
        ∑ T : Finset N,
          ((T.card : ℝ) * shapleyWeight (Fintype.card N) (T.card - 1) -
            ((Fintype.card N - T.card : ℕ) : ℝ) * shapleyWeight (Fintype.card N) T.card) *
          G.v T := by
      simp_rw [shapleyValue_eq_sum_weight, marginalContrib, mul_sub, Finset.sum_sub_distrib]
      rw [hpos, hneg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      ring
    rw [hexpand]
    rw [Finset.sum_eq_single Finset.univ]
    · have hn_pos : 1 ≤ Fintype.card N := Fintype.card_pos
      have hfac_ne : (Nat.factorial (Fintype.card N) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Finset.card_univ, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        card_mul_shapleyWeight_pred hn_pos le_rfl, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_self hfac_ne, one_mul]
    · intro T _ hT_ne_univ
      by_cases hT_empty : T = ∅
      · rw [hT_empty, G.empty_zero, mul_zero]
      · have hk_pos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT_empty)
        have hk_lt : T.card < Fintype.card N := by
          rw [← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ T, hT_ne_univ⟩)
        rw [card_mul_shapleyWeight_pred hk_pos hk_lt.le, sub_card_mul_shapleyWeight hk_lt,
          sub_self, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ Finset.univ) h
  · have : IsEmpty N := not_nonempty_iff.mp hN
    simp [G.empty_zero]

/-- The Shapley value of a finite coalitional game is an efficient payoff vector. [MSZ 18.18] -/
theorem shapleyValue_isEfficient : G.IsEfficient G.shapleyValue :=
  G.sum_shapleyValue

/-- The Shapley value solution concept satisfies the efficiency axiom. [MSZ 18.18] -/
theorem shapleyValue_satisfiesEfficiency :
    SatisfiesEfficiency (N := N) shapleyValue :=
  fun G => G.sum_shapleyValue

/-! ### Convex games -/

omit [Fintype N] in
/-- In a convex game, a player's marginal contribution increases with the
predecessor coalition under inclusion. [MSZ 17.54] -/
theorem marginalContrib_mono_of_isConvex (hG : G.IsConvex) {S T : Finset N} {i : N}
    (hST : S ⊆ T) (hi : i ∉ T) :
    G.marginalContrib i S ≤ G.marginalContrib i T := by
  have h := hG (insert i S) T
  rw [insert_union, union_eq_right.mpr hST, insert_inter_of_notMem hi,
    inter_eq_left.mpr hST] at h
  unfold marginalContrib
  linarith

/-- The Shapley value of a convex game belongs to its core. [MSZ 18.32] -/
theorem shapleyValue_mem_core_of_isConvex (hG : G.IsConvex) : G.shapleyValue ∈ G.Core := by
  refine ⟨G.shapleyValue_isEfficient, fun T => ?_⟩
  -- Keep the player set (and hence the weights) fixed, but ignore players outside T.
  let H : CoalitionalGame N ℝ :=
    { v := fun S => G.v (S ∩ T)
      empty_zero := by simp [G.empty_zero] }
  have hout (i : N) (hi : i ∉ T) : H.shapleyValue i = 0 := by
    rw [shapleyValue_eq_sum_weight]
    apply sum_eq_zero
    intro S _
    simp [marginalContrib, H, insert_inter_of_notMem hi]
  have hin (i : N) (hi : i ∈ T) : H.shapleyValue i ≤ G.shapleyValue i := by
    rw [shapleyValue_eq_sum_weight, shapleyValue_eq_sum_weight]
    apply sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_left _ (by unfold shapleyWeight; positivity)
    have h := G.marginalContrib_mono_of_isConvex hG (i := i)
      (show S ∩ T ⊆ S from inter_subset_left)
      (mem_filter.mp hS).2
    simpa only [H, marginalContrib, insert_inter_of_mem hi] using h
  change G.v T ≤ ∑ i ∈ T, G.shapleyValue i
  calc
    G.v T = H.v univ := by simp [H]
    _ = ∑ i : N, H.shapleyValue i := H.sum_shapleyValue.symm
    _ = ∑ i ∈ T, H.shapleyValue i :=
      (sum_subset (subset_univ T) (fun i _ hi => hout i hi)).symm
    _ ≤ ∑ i ∈ T, G.shapleyValue i := sum_le_sum hin

/-- A convex game has a nonempty core, witnessed by the Shapley value. [MSZ 17.55] -/
theorem core_nonempty_of_isConvex (hG : G.IsConvex) : G.Core.Nonempty :=
  ⟨G.shapleyValue, G.shapleyValue_mem_core_of_isConvex hG⟩

end CoalitionalGame
