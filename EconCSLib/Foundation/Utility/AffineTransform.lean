/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Foundation.Preference
public import EconCSLib.Foundation.Utility.Lottery
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# EconCSLib.Foundation.Utility.AffineTransform

Positive affine transformations of utility functions, their order-preservation
properties, and the uniqueness theorem for linear (expected) utility
representations over finite lotteries.

## Main definitions

* `IsPositiveAffineOf` — `v` is a positive affine transform of `u`

## Main results

* `IsPositiveAffineOf.preserves_le` — positive affine transform preserves `≤`
* `IsPositiveAffineOf.preserves_representation` — if `u` represents `≤`, so does `a·u + b`
* `IsPositiveAffineOf.symm` — positive affine transform is invertible [MSZ Ex 2.19]
* `IsPositiveAffineOf.isLinearUtility` — positive affine transforms preserve lottery linearity
* `IsLinearUtility.isPositiveAffineOf` — two linear utilities inducing the same order on lotteries
  differ by a positive affine transform [MSZ Thm 2.22]
* `IsLinearUtility.representsPreference_iff_isPositiveAffineOf` — biconditional uniqueness for
  linear utility representations of a lottery preference [MSZ Thm 2.22]
* `expectedValue_isPositiveAffineOf_iff` — expected-utility representations induce the same
  lottery preference iff their outcome payoffs differ by a positive affine transform [MSZ Thm 2.22]
* `expectedValue_representsPreference_iff_isPositiveAffineOf` — preference-representation version
  of outcome-level positive-affine uniqueness [MSZ Thm 2.22]

## References

* [MSZ] Chapter 2, Theorem 2.22, Exercise 2.19
-/

@[expose] public section

section AffineTransform

variable {X 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- `v` is a positive affine transformation of `u`: `v(x) = a · u(x) + b` with `a > 0`.
    Two utility functions related by a positive affine transform represent the same
    preference. [MSZ 2.22] -/
def IsPositiveAffineOf (u v : X → 𝕜) : Prop :=
  ∃ (a b : 𝕜), 0 < a ∧ ∀ x, v x = a * u x + b

/-- Positive affine transformation is reflexive (identity: a=1, b=0). -/
theorem IsPositiveAffineOf.refl (u : X → 𝕜) : IsPositiveAffineOf u u :=
  ⟨1, 0, one_pos, fun x => by ring⟩

/-- Positive affine transformation is transitive. -/
theorem IsPositiveAffineOf.trans {u v w : X → 𝕜}
    (h₁ : IsPositiveAffineOf u v) (h₂ : IsPositiveAffineOf v w) :
    IsPositiveAffineOf u w := by
  obtain ⟨a₁, b₁, ha₁, hv⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, hw⟩ := h₂
  exact ⟨a₂ * a₁, a₂ * b₁ + b₂, mul_pos ha₂ ha₁, fun x => by rw [hw, hv]; ring⟩

/-- A positive affine transform preserves the order: `u x ≤ u y ↔ v x ≤ v y`. -/
theorem IsPositiveAffineOf.preserves_le {u v : X → 𝕜}
    (h : IsPositiveAffineOf u v) (x y : X) :
    u x ≤ u y ↔ v x ≤ v y := by
  obtain ⟨a, b, ha, hv⟩ := h
  simp only [hv]
  constructor
  · intro hle
    have := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    linarith
  · intro hle
    have : a * u x + b ≤ a * u y + b := hle
    have : a * u x ≤ a * u y := by linarith
    exact le_of_mul_le_mul_left this ha

/-- If `u` represents a preference, so does any positive affine transform. [MSZ 2.22] -/
theorem IsPositiveAffineOf.preserves_representation [Preorder X] {u v : X → 𝕜}
    (h : IsPositiveAffineOf u v) (hrep : RepresentsPreference u) :
    RepresentsPreference v where
  le_iff a b := by
    rw [← h.preserves_le]
    exact hrep.le_iff a b

/-- Positive affine transformation is symmetric (invertible). [MSZ Ex 2.19]
    If `v(x) = a·u(x) + b` with `a > 0`, then `u(x) = (1/a)·v(x) + (-b/a)`. -/
theorem IsPositiveAffineOf.symm {u v : X → 𝕜}
    (h : IsPositiveAffineOf u v) : IsPositiveAffineOf v u := by
  obtain ⟨a, b, ha, hv⟩ := h
  exact ⟨1/a, -b/a, div_pos one_pos ha, fun x => by
    have ha' : a ≠ 0 := ne_of_gt ha
    field_simp [ha']; linarith [hv x]⟩

end AffineTransform

section PositiveAffineUniqueness

variable {O 𝕜 : Type*} [Fintype O] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A positive affine transformation of a linear utility on lotteries is again linear. -/
theorem IsPositiveAffineOf.isLinearUtility {u v : Lottery 𝕜 O → 𝕜}
    (h : IsPositiveAffineOf u v) (hu : IsLinearUtility u) :
    IsLinearUtility v := by
  obtain ⟨a, b, _, hv⟩ := h
  intro α hα₀ hα₁ L₁ L₂
  rw [hv, hu α hα₀ hα₁ L₁ L₂, hv L₁, hv L₂]
  ring

omit [IsStrictOrderedRing 𝕜] in
/-- A positive affine transformation of outcome payoffs induces the same positive affine
    transformation on expected utilities over lotteries. -/
theorem IsPositiveAffineOf.expectedValue {f g : O → 𝕜}
    (h : IsPositiveAffineOf f g) :
    IsPositiveAffineOf (fun L : Lottery 𝕜 O => Lottery.expectedValue L f)
      (fun L : Lottery 𝕜 O => Lottery.expectedValue L g) := by
  obtain ⟨a, b, ha, hg⟩ := h
  refine ⟨a, b, ha, fun L => ?_⟩
  have hfg : g = a • f + (fun _ => b) := by
    funext o
    simp [hg o, Pi.smul_apply, smul_eq_mul]
  change wsum L g = a * wsum L f + b
  rw [hfg, wsum_add, wsum_smul, wsum_const]

/-- **Positive-affine uniqueness of linear utility** [MSZ Ch. 2, Thm. 2.22]:
    if two linear utility functionals `u, v` over finite lotteries induce the same
    weak preference relation, then `v` is a positive affine transformation of `u`.

    Holds over any ordered field without continuity or non-degeneracy assumptions:
    constant utilities are handled directly, and otherwise any pair `Lmin, Lmax`
    with `u Lmin < u Lmax` determines the unique slope and intercept via `Lottery.mix`. -/
theorem IsLinearUtility.isPositiveAffineOf {u v : Lottery 𝕜 O → 𝕜}
    (hu : IsLinearUtility u) (hv : IsLinearUtility v)
    (hsame : ∀ L₁ L₂ : Lottery 𝕜 O, u L₁ ≤ u L₂ ↔ v L₁ ≤ v L₂) :
    IsPositiveAffineOf u v := by
  have heq : ∀ L₁ L₂ : Lottery 𝕜 O, u L₁ = u L₂ ↔ v L₁ = v L₂ := fun L₁ L₂ => by
    simp only [le_antisymm_iff, hsame]
  have hlt : ∀ L₁ L₂ : Lottery 𝕜 O, u L₁ < u L₂ ↔ v L₁ < v L₂ := fun L₁ L₂ => by
    simp only [lt_iff_le_not_ge, hsame]
  by_cases hconst : ∀ L₁ L₂ : Lottery 𝕜 O, u L₁ = u L₂
  · by_cases hne : Nonempty (Lottery 𝕜 O)
    · obtain ⟨L₀⟩ := hne
      refine ⟨1, v L₀ - u L₀, one_pos, fun L => ?_⟩
      have huL : u L = u L₀ := hconst L L₀
      have hvL : v L = v L₀ := (heq L L₀).mp huL
      linarith
    · exact ⟨1, 0, one_pos, fun L => (hne ⟨L⟩).elim⟩
  · push Not at hconst
    obtain ⟨L₀, L₁, hne⟩ := hconst
    obtain ⟨Lmin, Lmax, hu_lt⟩ : ∃ Lmin Lmax : Lottery 𝕜 O, u Lmin < u Lmax := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨L₀, L₁, h⟩
      · exact ⟨L₁, L₀, h⟩
    have hv_lt : v Lmin < v Lmax := (hlt Lmin Lmax).mp hu_lt
    have hdu : 0 < u Lmax - u Lmin := sub_pos.mpr hu_lt
    have hdv : 0 < v Lmax - v Lmin := sub_pos.mpr hv_lt
    let a : 𝕜 := (v Lmax - v Lmin) / (u Lmax - u Lmin)
    let b : 𝕜 := v Lmin - a * u Lmin
    have ha : 0 < a := div_pos hdv hdu
    refine ⟨a, b, ha, fun L => ?_⟩
    rcases lt_or_ge (u L) (u Lmin) with hbelow | hge_min
    · -- Case 1: u L < u Lmin < u Lmax
      have hden : 0 < u Lmax - u L := by linarith
      let α : 𝕜 := (u Lmin - u L) / (u Lmax - u L)
      have hα₀ : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden)
      have hα₁ : α ≤ 1 := (div_le_one hden).mpr (by linarith)
      let M := Lottery.mix α hα₀ hα₁ Lmax L
      have huM : u M = u Lmin := by
        rw [hu α hα₀ hα₁ Lmax L]
        have hden_ne : u Lmax - u L ≠ 0 := ne_of_gt hden
        dsimp only [α]
        field_simp [hden_ne]
        ring
      have hvM : v M = v Lmin := (heq M Lmin).mp huM
      rw [hv α hα₀ hα₁ Lmax L] at hvM
      have hdu_ne : u Lmax - u Lmin ≠ 0 := ne_of_gt hdu
      have hden_ne : u Lmax - u L ≠ 0 := ne_of_gt hden
      dsimp only [a, b, α] at hvM ⊢
      field_simp [hdu_ne, hden_ne] at hvM ⊢
      nlinarith
    · rcases le_or_gt (u L) (u Lmax) with hmid | habove
      · -- Case 2: u Lmin ≤ u L ≤ u Lmax
        let α : 𝕜 := (u L - u Lmin) / (u Lmax - u Lmin)
        have hα₀ : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdu)
        have hα₁ : α ≤ 1 := (div_le_one hdu).mpr (by linarith)
        let M := Lottery.mix α hα₀ hα₁ Lmax Lmin
        have huM : u M = u L := by
          rw [hu α hα₀ hα₁ Lmax Lmin]
          have hdu_ne : u Lmax - u Lmin ≠ 0 := ne_of_gt hdu
          dsimp only [α]
          field_simp [hdu_ne]
          ring
        have hvM : v M = v L := (heq M L).mp huM
        rw [hv α hα₀ hα₁ Lmax Lmin] at hvM
        have hdu_ne : u Lmax - u Lmin ≠ 0 := ne_of_gt hdu
        dsimp only [a, b, α] at hvM ⊢
        field_simp [hdu_ne] at hvM ⊢
        linarith
      · -- Case 3: u Lmin < u Lmax < u L
        have hden : 0 < u L - u Lmin := by linarith
        let α : 𝕜 := (u Lmax - u Lmin) / (u L - u Lmin)
        have hα₀ : 0 ≤ α := div_nonneg (le_of_lt hdu) (le_of_lt hden)
        have hα₁ : α ≤ 1 := (div_le_one hden).mpr (by linarith)
        let M := Lottery.mix α hα₀ hα₁ L Lmin
        have huM : u M = u Lmax := by
          rw [hu α hα₀ hα₁ L Lmin]
          have hden_ne : u L - u Lmin ≠ 0 := ne_of_gt hden
          dsimp only [α]
          field_simp [hden_ne]
          ring
        have hvM : v M = v Lmax := (heq M Lmax).mp huM
        rw [hv α hα₀ hα₁ L Lmin] at hvM
        have hdu_ne : u Lmax - u Lmin ≠ 0 := ne_of_gt hdu
        have hden_ne : u L - u Lmin ≠ 0 := ne_of_gt hden
        dsimp only [a, b, α] at hvM ⊢
        field_simp [hdu_ne, hden_ne] at hvM ⊢
        nlinarith

/-- Two linear utilities over finite lotteries induce the same weak order if and only if
    they differ by a positive affine transformation. [MSZ Ch. 2, Thm. 2.22] -/
theorem IsLinearUtility.isPositiveAffineOf_iff {u v : Lottery 𝕜 O → 𝕜}
    (hu : IsLinearUtility u) (hv : IsLinearUtility v) :
    (∀ L₁ L₂ : Lottery 𝕜 O, u L₁ ≤ u L₂ ↔ v L₁ ≤ v L₂) ↔ IsPositiveAffineOf u v :=
  ⟨hu.isPositiveAffineOf hv, fun h => h.preserves_le⟩

/-- Two linear utility representations of the same lottery preference differ by a
    positive affine transformation. [MSZ Ch. 2, Thm. 2.22] -/
theorem IsLinearUtility.isPositiveAffineOf_of_representsPreference
    [Preorder (Lottery 𝕜 O)] {u v : Lottery 𝕜 O → 𝕜}
    (hu : IsLinearUtility u) (hv : IsLinearUtility v)
    (hrep_u : RepresentsPreference u) (hrep_v : RepresentsPreference v) :
    IsPositiveAffineOf u v :=
  hu.isPositiveAffineOf hv fun L₁ L₂ => (hrep_u.le_iff L₁ L₂).symm.trans (hrep_v.le_iff L₁ L₂)

/-- Biconditional uniqueness of linear utility representations: given a linear utility `u`
    representing a preference over lotteries, another linear utility `v` represents the same
    preference if and only if `v` is a positive affine transformation of `u`.
    [MSZ Ch. 2, Thm. 2.22] -/
theorem IsLinearUtility.representsPreference_iff_isPositiveAffineOf
    [Preorder (Lottery 𝕜 O)] {u v : Lottery 𝕜 O → 𝕜}
    (hu : IsLinearUtility u) (hv : IsLinearUtility v)
    (hrep_u : RepresentsPreference u) :
    RepresentsPreference v ↔ IsPositiveAffineOf u v :=
  ⟨fun hrep_v => hu.isPositiveAffineOf_of_representsPreference hv hrep_u hrep_v,
   fun haff => haff.preserves_representation hrep_u⟩

/-- **Expected-utility uniqueness on outcome payoffs** [MSZ Ch. 2, Thm. 2.22]:
    two outcome utility functions `f, g : O → 𝕜` induce the same expected-utility
    preference over finite lotteries if and only if `g` is a positive affine
    transformation of `f`. -/
theorem expectedValue_isPositiveAffineOf_iff {f g : O → 𝕜} :
    (∀ L₁ L₂ : Lottery 𝕜 O,
      Lottery.expectedValue L₁ f ≤ Lottery.expectedValue L₂ f ↔
      Lottery.expectedValue L₁ g ≤ Lottery.expectedValue L₂ g) ↔
    IsPositiveAffineOf f g := by
  classical
  constructor
  · intro hsame
    obtain ⟨a, b, ha, hL⟩ :=
      (expectedValue_isLinearUtility (𝕜 := 𝕜) f).isPositiveAffineOf
        (expectedValue_isLinearUtility (𝕜 := 𝕜) g) hsame
    refine ⟨a, b, ha, fun o => ?_⟩
    have ho := hL (Lottery.pure (𝕜 := 𝕜) o)
    simpa only [Lottery.expectedValue_pure] using ho
  · intro haff
    exact haff.expectedValue.preserves_le

/-- Outcome-level uniqueness for `RepresentsPreference`: if expected utility with payoff `f`
    represents a preference on finite lotteries, then expected utility with payoff `g`
    represents the same preference if and only if `g` is a positive affine transform of `f`.
    [MSZ Ch. 2, Thm. 2.22] -/
theorem expectedValue_representsPreference_iff_isPositiveAffineOf
    [Preorder (Lottery 𝕜 O)] {f g : O → 𝕜}
    (hrep_f : RepresentsPreference (fun L : Lottery 𝕜 O => Lottery.expectedValue L f)) :
    RepresentsPreference (fun L : Lottery 𝕜 O => Lottery.expectedValue L g) ↔
      IsPositiveAffineOf f g := by
  rw [← expectedValue_isPositiveAffineOf_iff (𝕜 := 𝕜)]
  constructor
  · intro hrep_g L₁ L₂
    exact (hrep_f.le_iff L₁ L₂).symm.trans (hrep_g.le_iff L₁ L₂)
  · intro hsame
    exact ⟨fun L₁ L₂ => (hrep_f.le_iff L₁ L₂).trans (hsame L₁ L₂)⟩

end PositiveAffineUniqueness
