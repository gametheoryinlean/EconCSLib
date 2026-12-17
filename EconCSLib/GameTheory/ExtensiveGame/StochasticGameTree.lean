/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.ExtensiveGame.GameTree
import EconCSLib.Math.Probability.FiniteLaw
import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega

/-!
# EconCSLib.GameTheory.ExtensiveGame.StochasticGameTree

Finite perfect-information game trees with normalized chance nodes.

This module intentionally keeps stochastic trees separate from the existing
no-chance `GameTree` type. A chance node contains a `FiniteLaw` on the finite
nonempty type of child occurrences. Nonnegativity and total mass one are
therefore construction invariants rather than optional side conditions.

Operational player choices are indexed by the path of child indices from the
root. Equal subtree values at different occurrences can consequently receive
different choices.

## Main definitions

* `StochasticGameTree` — terminal, player, and chance nodes.
* `StochasticGameTree.Policy` — occurrence-sensitive pure contingent choices.
* `StochasticGameTree.expectedPayoffWithFuel` — executable fuel-bounded
  expected-payoff evaluator.
* `StochasticGameTree.expectedPayoffAtFuel` — root evaluator at an explicit
  finite horizon.
* `StochasticGameTree.depth` and `StochasticGameTree.expectedPayoff` — a
  horizon that reaches every leaf, and the untruncated expected payoff.
* `StochasticGameTree.ofGameTree` — embed ordinary no-chance trees.

The path records the child index at every player or chance transition.
-/

inductive StochasticGameTree (N : Type*) : Type _
  | Leaf (payoff : N → ℝ) : StochasticGameTree N
  | Player (mover : N) (arity : ℕ)
      (child : Fin (arity + 1) → StochasticGameTree N) :
      StochasticGameTree N
  | Chance (arity : ℕ)
      (child : Fin (arity + 1) → StochasticGameTree N)
      (law : FiniteLaw (Fin (arity + 1))) :
      StochasticGameTree N

namespace StochasticGameTree

variable {N : Type*}

/-- Turn a nonempty head-and-tail family into a function on its finite child
occurrence type. -/
def childrenOfList (head : StochasticGameTree N)
    (tail : List (StochasticGameTree N)) :
    Fin (tail.length + 1) → StochasticGameTree N
  | ⟨0, _⟩ => head
  | ⟨index + 1, hindex⟩ =>
      tail.get ⟨index, by omega⟩

/-- An occurrence-sensitive pure policy.

The first argument is the path of child indices from the root to the current
player node. It prevents equal subtree values at different occurrences from
being silently identified. -/
def Policy (N : Type*) : Type _ :=
  (path : List ℕ) → (mover : N) →
    (arity : ℕ) →
    (child : Fin (arity + 1) → StochasticGameTree N) →
      Fin (arity + 1)

/-- The head-selecting policy, useful when player choices are irrelevant. -/
def headPolicy : Policy N :=
  fun _path _mover arity _child =>
    ⟨0, Nat.zero_lt_succ arity⟩

mutual
  private def compileGameTree : GameTree N ℝ → StochasticGameTree N
    | GameTree.Leaf payoff => StochasticGameTree.Leaf payoff
    | GameTree.Node mover head tail =>
        let compiledHead := compileGameTree head
        let compiledTail := compileGameTreeList tail
        StochasticGameTree.Player mover compiledTail.length
          (childrenOfList compiledHead compiledTail)

  private def compileGameTreeList : List (GameTree N ℝ) →
      List (StochasticGameTree N)
    | [] => []
    | head :: tail => compileGameTree head :: compileGameTreeList tail
end

/-- Embed an ordinary no-chance real-payoff `GameTree` into the stochastic
tree layer. -/
def ofGameTree (tree : GameTree N ℝ) : StochasticGameTree N :=
  compileGameTree tree

/-- Fuel-bounded expected payoff under an occurrence-sensitive pure policy.

If fuel runs out, the default payoff is zero. At chance nodes this is the
finite expectation under the constructor's normalized law; callers choose
the horizon explicitly through `expectedPayoffAtFuel`. -/
def expectedPayoffWithFuel (fuel : ℕ) (policy : Policy N)
    (path : List ℕ) (g : StochasticGameTree N) (i : N) : ℝ :=
  match fuel with
  | 0 => 0
  | n + 1 =>
      match g with
      | Leaf p => p i
      | Player mover arity child =>
          let choice := policy path mover arity child
          expectedPayoffWithFuel n policy
            (path ++ [choice.1]) (child choice) i
      | Chance _ child law =>
          (law.atoms.map fun atom =>
            (atom.2 : ℝ) *
              expectedPayoffWithFuel n policy
                (path ++ [atom.1.1]) (child atom.1) i).sum

/-- Expected payoff from the root at an explicit finite horizon.

The horizon specifies the truncation, including zero payoff when fuel is
exhausted at a leaf. An arbitrary supplied horizon need not reach every leaf;
`expectedPayoffAtFuel_eq_expectedPayoff` shows that every horizon of at least
`depth g` gives the untruncated value. -/
def expectedPayoffAtFuel (fuel : ℕ) (policy : Policy N)
    (g : StochasticGameTree N) (i : N) : ℝ :=
  expectedPayoffWithFuel fuel policy [] g i

/-- The number of nodes on a longest root-to-leaf path. A leaf has depth one,
and an internal node adds one to the largest depth of its children. -/
def depth : StochasticGameTree N → ℕ
  | Leaf _ => 1
  | Player _ arity child =>
      (Finset.univ.sup fun index : Fin (arity + 1) => depth (child index)) + 1
  | Chance arity child _ =>
      (Finset.univ.sup fun index : Fin (arity + 1) => depth (child index)) + 1

/-- Every horizon of at least `depth g` reaches every leaf, so the truncated
value no longer depends on the horizon. -/
theorem expectedPayoffWithFuel_eq_of_depth_le (policy : Policy N) (i : N) :
    ∀ (g : StochasticGameTree N) {fuel fuel' : ℕ} (path : List ℕ),
      depth g ≤ fuel → depth g ≤ fuel' →
        expectedPayoffWithFuel fuel policy path g i =
          expectedPayoffWithFuel fuel' policy path g i := by
  intro g
  induction g with
  | Leaf payoff =>
      intro fuel fuel' path hfuel hfuel'
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hfuel'
      rfl
  | Player mover arity child ih =>
      intro fuel fuel' path hfuel hfuel'
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hfuel)
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hfuel')
      have hchild (index : Fin (arity + 1)) :
          depth (child index) ≤
            Finset.univ.sup fun index : Fin (arity + 1) => depth (child index) :=
        Finset.le_sup (f := fun index => depth (child index)) (Finset.mem_univ index)
      simp only [depth, Nat.add_le_add_iff_right] at hfuel hfuel'
      exact ih _ _ ((hchild _).trans hfuel) ((hchild _).trans hfuel')
  | Chance arity child law ih =>
      intro fuel fuel' path hfuel hfuel'
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hfuel)
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hfuel')
      have hchild (index : Fin (arity + 1)) :
          depth (child index) ≤
            Finset.univ.sup fun index : Fin (arity + 1) => depth (child index) :=
        Finset.le_sup (f := fun index => depth (child index)) (Finset.mem_univ index)
      simp only [depth, Nat.add_le_add_iff_right] at hfuel hfuel'
      simp only [expectedPayoffWithFuel]
      congr 1
      refine List.map_congr_left fun atom _ => ?_
      rw [ih atom.1 _ ((hchild _).trans hfuel) ((hchild _).trans hfuel')]

/-- Expected payoff from the root with enough fuel to reach every leaf. -/
def expectedPayoff (policy : Policy N) (g : StochasticGameTree N) (i : N) : ℝ :=
  expectedPayoffAtFuel (depth g) policy g i

/-- A horizon of at least `depth g` computes the untruncated expected payoff. -/
theorem expectedPayoffAtFuel_eq_expectedPayoff (policy : Policy N)
    {g : StochasticGameTree N} {fuel : ℕ} (hfuel : depth g ≤ fuel) (i : N) :
    expectedPayoffAtFuel fuel policy g i = expectedPayoff policy g i :=
  expectedPayoffWithFuel_eq_of_depth_le policy i g [] hfuel le_rfl

/-- The fair law on the two children of a binary chance node. -/
def fairCoinLaw : FiniteLaw (Fin 2) where
  atoms := [(0, 1 / 2), (1, 1 / 2)]
  normalized := by norm_num

/-- A one-step fair coin: player `0` wins on heads and player `1` on tails. -/
def fairCoinGame : StochasticGameTree (Fin 2) :=
  Chance 1 (fun side => Leaf fun i => if i = side then 1 else 0) fairCoinLaw

/-- Player `0` wins the fair coin with probability one half. -/
theorem fairCoin_expected_player0 :
    expectedPayoff (headPolicy : Policy (Fin 2)) fairCoinGame 0 = 1 / 2 := by
  rw [← expectedPayoffAtFuel_eq_expectedPayoff headPolicy (fuel := 2) (by decide)]
  norm_num [expectedPayoffAtFuel, expectedPayoffWithFuel, fairCoinGame, fairCoinLaw]

end StochasticGameTree
