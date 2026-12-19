/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import EconCSLib

/-!
# Client checks for finite probability coordinates

Import only the stable entry point. Lotteries retain their function coordinates,
and conversion to Mathlib's finitely supported simplex preserves each weight.
-/

variable {I J : Type*} [Fintype I] [Fintype J]

example : simplexWeights ℝ I = {p : I → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := rfl

example (p : Lottery ℝ I) (i : I) : (simplexWeights.equiv p).weights i = p.val i :=
  simplexWeights.equiv_weights p i

example (p : Convexity.StdSimplex ℝ I) :
    simplexWeights.equiv (simplexWeights.ofStdSimplex p) = p :=
  simplexWeights.equiv.apply_symm_apply p

example (p : Lottery ℝ I) : simplexWeights.ofStdSimplex (simplexWeights.equiv p) = p :=
  simplexWeights.equiv.symm_apply_apply p

example [DecidableEq J] (p : Lottery ℝ I) (f : I → J) (j : J) :
    (simplexWeights.map f p).val j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), p i :=
  rfl

example [DecidableEq J] (p : Lottery ℝ I) (f : I → J) :
    (simplexWeights.map f p).val = FunOnFinite.linearMap ℝ ℝ f p.val :=
  simplexWeights.map_val f p

example [DecidableEq I] (i : I) (u : I → ℝ) :
    Lottery.expectedValue (stdSimplex.pure i) u = u i :=
  Lottery.expectedValue_pure i u

/-- A computable pushforward merges both preimages of the constant label. -/
example :
    (simplexWeights.map (fun _ : Bool => false) (stdSimplex.pure (𝕜 := ℚ) true)).val false = 1 := by
  decide +kernel

-- Function application and the underlying coordinates agree definitionally.
example (x : simplexWeights ℚ I) (i : I) : x i = x.val i := rfl

example (x : simplexWeights ℚ I) : ∑ i, x.val i = 1 := by simp

example [DecidableEq I] (i : I) : stdSimplex.pure (𝕜 := ℚ) i i = 1 := by simp

example (x y : simplexWeights ℚ I) (i : I) :
    stdSimplex.mix 1 zero_le_one le_rfl x y i = x i := by simp

example (x : simplexWeights ℚ I) (i : I) : 0 ≤ x i ∧ 0 ≤ x.val i := by simp

example [DecidableEq I] (i : I) : (stdSimplex.pure (𝕜 := ℚ) i).val i = 1 := by simp

example (x y : simplexWeights ℚ I) (i : I) :
    (stdSimplex.mix 1 zero_le_one le_rfl x y).val i = x.val i := by simp
