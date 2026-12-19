/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import Mathlib.Data.Finset.Max
public import EconCSLib.GameTheory.CoalitionalGame.ShapleyValue

/-!
# EconCSLib.GameTheory.CoalitionalGame.ShapleyUniqueness

The four axioms determine the payoff of every player on a unanimity game
with an arbitrary real prize. Eliminating coalitions in order of increasing
size then gives uniqueness by additivity, without assuming homogeneity.

## Main definitions

* `unanimityGame` scales the carrier game of a nonempty coalition by a real prize.

## Main results

* `payoff_unanimityGame` divides the prize equally among the required players.
* `unanimityGame_induction` reduces a property of arbitrary games to the zero game
  and closure under adding a scaled carrier game.
* `shapleyValue_unique` identifies any solution satisfying the four axioms.
* `shapleyValue_iff` also proves the converse.

## References

* [MSZ] Chapter 18
-/

@[expose] public section

open Finset

namespace CoalitionalGame

variable {N : Type*} [DecidableEq N]

/-- The carrier game of a nonempty coalition `T`, scaled by `c`. A coalition receives
`c` if it contains `T` and zero otherwise. [MSZ 18.19, 18.21] -/
def unanimityGame (T : Finset N) (hT : T.Nonempty) (c : ℝ) : CoalitionalGame N ℝ where
  v S := if T ⊆ S then c else 0
  empty_zero := by simp [hT.ne_empty]

/-- A player outside the required coalition cannot affect the prize. -/
theorem unanimityGame_isNullPlayer {T : Finset N} (hT : T.Nonempty) (c : ℝ)
    {i : N} (hi : i ∉ T) : (unanimityGame T hT c).IsNullPlayer i := by
  intro S _
  simp only [unanimityGame, subset_insert_iff_of_notMem hi]

/-- Two required players are symmetric, even when the prize is negative. -/
theorem unanimityGame_areSymmetric {T : Finset N} (hT : T.Nonempty) (c : ℝ)
    {i j : N} (hi : i ∈ T) (hj : j ∈ T) : (unanimityGame T hT c).AreSymmetric i j := by
  intro S hSi hSj
  by_cases h : i = j
  · rw [h]
  have h₁ : ¬ T ⊆ insert i S := fun hs => hSj ((mem_insert.mp (hs hj)).resolve_left (Ne.symm h))
  have h₂ : ¬ T ⊆ insert j S := fun hs => hSi ((mem_insert.mp (hs hi)).resolve_left h)
  simp [unanimityGame, h₁, h₂]

variable [Fintype N]

/-- Efficiency, symmetry and the null player axiom give each member of `T` an equal
share of the prize and each outsider zero. [MSZ 18.21] -/
theorem payoff_unanimityGame {φ : CoalitionalGame N ℝ → N → ℝ}
    (he : SatisfiesEfficiency φ) (hs : SatisfiesSymmetry φ) (hn : SatisfiesNullPlayer φ)
    {T : Finset N} (hT : T.Nonempty) (c : ℝ) (i : N) :
    φ (unanimityGame T hT c) i = if i ∈ T then c / T.card else 0 := by
  let U := unanimityGame T hT c
  have hout (j : N) (hj : j ∉ T) : φ U j = 0 := hn U j (unanimityGame_isNullPlayer hT c hj)
  split
  next hi =>
    apply (eq_div_iff (by exact_mod_cast hT.card_pos.ne' : (T.card : ℝ) ≠ 0)).mpr
    calc
      φ U i * T.card = T.card • φ U i := by rw [nsmul_eq_mul, mul_comm]
      _ = ∑ j ∈ T, φ U j :=
        (sum_eq_card_nsmul fun j hj => hs U j i (unanimityGame_areSymmetric hT c hj hi)).symm
      _ = ∑ j, φ U j := sum_subset (subset_univ T) fun j _ hj => hout j hj
      _ = c := by rw [he]; simp [U, unanimityGame]
  next hi => exact hout i hi

/-- The Shapley value satisfies symmetry by permuting equally weighted predecessor
coalitions. [MSZ 18.18] -/
theorem shapleyValue_satisfiesSymmetry : SatisfiesSymmetry (N := N) shapleyValue := by
  intro G i j hij
  have fixed (S : Finset N) (hi : i ∉ S) (hj : j ∉ S) :
      S.map (Equiv.swap i j).toEmbedding = S := by
    ext a
    rw [mem_map_equiv, Equiv.symm_swap]
    by_cases ai : a = i
    · simp [ai, hi, hj]
    by_cases aj : a = j
    · simp [aj, hi, hj]
    rw [Equiv.swap_apply_of_ne_of_ne ai aj]
  rw [shapleyValue_eq_sum_weight, shapleyValue_eq_sum_weight]
  apply sum_equiv (Equiv.swap i j).finsetCongr
  · intro S
    simp only [mem_filter, mem_univ, true_and, Equiv.finsetCongr_apply, mem_map_equiv,
      Equiv.symm_swap, Equiv.swap_apply_right]
  intro S hS
  have hi := (mem_filter.mp hS).2
  rw [Equiv.finsetCongr_apply, card_map]
  congr 1
  unfold marginalContrib
  by_cases hj : j ∈ S
  · have hi' : i ∉ S.erase j := fun h => hi (mem_of_mem_erase h)
    have h := hij (S.erase j) hi' (notMem_erase _ _)
    rw [insert_erase hj] at h
    have hm : S.map (Equiv.swap i j).toEmbedding = insert i (S.erase j) := by
      calc
        _ = (insert j (S.erase j)).map (Equiv.swap i j).toEmbedding := by rw [insert_erase hj]
        _ = _ := by rw [map_insert, fixed _ hi' (notMem_erase _ _)]; simp
    rw [hm, h, insert_comm j i, insert_erase hj]
  · rw [fixed S hi hj, hij S hi hj]

/-- A null player has zero Shapley value since every marginal contribution
vanishes. [MSZ 18.18] -/
theorem shapleyValue_satisfiesNullPlayer : SatisfiesNullPlayer (N := N) shapleyValue := by
  intro G i hi
  rw [shapleyValue_eq_sum_weight]
  apply sum_eq_zero
  intro S hS
  simp [marginalContrib, hi S (mem_filter.mp hS).2]

/-- The marginal contribution formula is additive in the game. [MSZ 18.18] -/
theorem shapleyValue_satisfiesAdditivity : SatisfiesAdditivity (N := N) shapleyValue := by
  intro G H i
  simp only [shapleyValue_eq_sum_weight, marginalContrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  ring

omit [Fintype N] in
/-- Induction on games by successively removing unanimity games with real prizes.
The step only needs closure under adding one such game. This is the induction
form of the carrier game decomposition. [MSZ 18.20] -/
theorem unanimityGame_induction [Finite N] {P : CoalitionalGame N ℝ → Prop}
    (zero : ∀ G, (∀ S, G.v S = 0) → P G)
    (step : ∀ G, P G → ∀ (T : Finset N) (hT : T.Nonempty) (c : ℝ),
      P ⟨fun S => G.v S + (unanimityGame T hT c).v S, by
        rw [G.empty_zero, (unanimityGame T hT c).empty_zero, add_zero]⟩)
    (G : CoalitionalGame N ℝ) : P G := by
  let := Fintype.ofFinite N
  -- R records unprocessed coalitions. The residual vanishes on all subsets
  -- of every processed coalition, even if some other zero worths change.
  suffices aux : ∀ R : Finset (Finset N), ∅ ∉ R →
      ∀ H : CoalitionalGame N ℝ, (∀ A ∉ R, ∀ S ⊆ A, H.v S = 0) → P H by
    apply aux (univ.erase ∅) (notMem_erase _ _) G
    intro A hA S hS
    have h : A = ∅ := by simpa using hA
    subst A
    rw [subset_empty.mp hS, G.empty_zero]
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR H hz
    by_cases h : R.Nonempty
    · obtain ⟨T, hTR, hmin⟩ := R.exists_min_image Finset.card h
      have hT : T.Nonempty := nonempty_iff_ne_empty.mpr (fun e => hR (e ▸ hTR))
      let U := unanimityGame T hT (H.v T)
      let K : CoalitionalGame N ℝ :=
        ⟨fun S => H.v S - U.v S, by rw [H.empty_zero, U.empty_zero, sub_zero]⟩
      have hK : P K := by
        apply ih (R.erase T) (erase_ssubset hTR) (fun he => hR (mem_of_mem_erase he)) K
        intro A hA S hS
        change H.v S - U.v S = 0
        by_cases hAR : A ∈ R
        · have he : A = T := by
            by_contra hne
            exact hA (mem_erase.mpr ⟨hne, hAR⟩)
          subst A
          by_cases hST : S = T
          · subst S
            simp [U, unanimityGame]
          have hs : S ∉ R := fun hs => hST (eq_of_subset_of_card_le hS (hmin S hs))
          have ht : ¬ T ⊆ S := fun ht => hST (Subset.antisymm hS ht)
          simp [U, unanimityGame, ht, hz S hs S (Subset.refl S)]
        · have hu : U.v S = 0 := by
            by_cases ht : T ⊆ S
            · simp [U, unanimityGame, hz A hAR T (ht.trans hS)]
            · simp [U, unanimityGame, ht]
          rw [hu, hz A hAR S hS, sub_zero]
      have hadd : (⟨fun S => K.v S + U.v S, by simp [K.empty_zero, U.empty_zero]⟩ :
          CoalitionalGame N ℝ) = H := by
        congr 1
        funext S
        exact sub_add_cancel _ _
      rw [← hadd]
      exact step K hK T hT (H.v T)
    · exact zero H fun S => hz S (fun hs => h ⟨S, hs⟩) S (Subset.refl S)

/-- Any rule satisfying the four Shapley axioms agrees with the Shapley value.
[MSZ 18.15] -/
theorem shapleyValue_unique {φ : CoalitionalGame N ℝ → N → ℝ}
    (he : SatisfiesEfficiency φ) (hs : SatisfiesSymmetry φ)
    (hn : SatisfiesNullPlayer φ) (ha : SatisfiesAdditivity φ) :
    φ = shapleyValue := by
  funext G
  induction G using unanimityGame_induction with
  | zero G hG =>
    funext i
    have hi : G.IsNullPlayer i := fun S _ => (hG _).trans (hG S).symm
    exact (hn G i hi).trans (shapleyValue_satisfiesNullPlayer G i hi).symm
  | step G ih T hT c =>
    funext i
    rw [ha, shapleyValue_satisfiesAdditivity, ih, payoff_unanimityGame he hs hn,
      payoff_unanimityGame shapleyValue_satisfiesEfficiency shapleyValue_satisfiesSymmetry
        shapleyValue_satisfiesNullPlayer]

/-- The four axioms characterize the Shapley value. [MSZ 18.13, 18.15] -/
theorem shapleyValue_iff (φ : CoalitionalGame N ℝ → N → ℝ) :
    (SatisfiesEfficiency φ ∧ SatisfiesSymmetry φ ∧ SatisfiesNullPlayer φ ∧
      SatisfiesAdditivity φ) ↔ φ = shapleyValue := by
  refine ⟨fun ⟨he, hs, hn, ha⟩ => shapleyValue_unique he hs hn ha, ?_⟩
  rintro rfl
  exact ⟨shapleyValue_satisfiesEfficiency, shapleyValue_satisfiesSymmetry,
    shapleyValue_satisfiesNullPlayer, shapleyValue_satisfiesAdditivity⟩

end CoalitionalGame
