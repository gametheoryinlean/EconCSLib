/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.ExtensiveGame.GameTreePositional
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

Payoffs live in an arbitrary carrier `K`. The tree, `Policy`, `depth` and
`ofGameTree` need no structure on `K`; the evaluators need
`[DivisionSemiring K] [CharZero K]` to weight children by the rational chance
probabilities. Characteristic zero keeps rational denominators invertible. Use `K := ℚ` for decidable payoffs that
the kernel can evaluate, and `K := ℝ` for analytic use.

## Main definitions

* `StochasticGameTree N K` — terminal, player, and chance nodes with
  payoffs in `K`.
* `StochasticGameTree.Policy` — occurrence-sensitive pure contingent choices.
* `StochasticGameTree.expectedPayoffFrom` — executable expected payoff from a
  position, by structural recursion on the tree.
* `StochasticGameTree.expectedPayoff` — the untruncated expected payoff from
  the root.
* `StochasticGameTree.expectedPayoffWithFuel` and
  `StochasticGameTree.expectedPayoffAtFuel` — fuel-bounded evaluators, the
  bridge to bounded execution; they return zero when fuel runs out before a
  leaf.
* `StochasticGameTree.depth` — a horizon that reaches every leaf.
* `StochasticGameTree.ofGameTree` — embed ordinary no-chance trees.
* `StochasticGameTree.Policy.toPositional` — read a policy as a
  position-indexed strategy on no-chance trees.

## Main results

* `StochasticGameTree.expectedPayoffWithFuel_eq_expectedPayoffFrom` and
  `StochasticGameTree.expectedPayoffAtFuel_eq_expectedPayoff` — every horizon
  of at least `depth g` gives the untruncated value.
* `StochasticGameTree.expectedPayoffFrom_ofGameTree` and
  `StochasticGameTree.expectedPayoff_ofGameTree` — on an embedded no-chance
  tree, the expected payoff is `GameTree.positionalOutcome` of
  `policy.toPositional`.

The path records the child index at every player or chance transition.
-/

/-- A finite perfect-information game tree with chance nodes and payoffs in
`K`. Player and chance nodes have `arity + 1` children, and a chance node
carries a normalized law on them. -/
inductive StochasticGameTree (N : Type*) (K : Type*) : Type _
  | Leaf (payoff : N → K) : StochasticGameTree N K
  | Player (mover : N) (arity : ℕ)
      (child : Fin (arity + 1) → StochasticGameTree N K) :
      StochasticGameTree N K
  | Chance (arity : ℕ)
      (child : Fin (arity + 1) → StochasticGameTree N K)
      (law : FiniteLaw (Fin (arity + 1))) :
      StochasticGameTree N K

namespace StochasticGameTree

variable {N K : Type*}

/-- Turn a nonempty head-and-tail family into a function on its finite child
occurrence type. -/
def childrenOfList (head : StochasticGameTree N K)
    (tail : List (StochasticGameTree N K)) :
    Fin (tail.length + 1) → StochasticGameTree N K
  | ⟨0, _⟩ => head
  | ⟨index + 1, hindex⟩ =>
      tail.get ⟨index, by omega⟩

/-- An occurrence-sensitive pure policy.

The first argument is the path of child indices from the root to the current
player node. It prevents equal subtree values at different occurrences from
being silently identified. -/
def Policy (N K : Type*) : Type _ :=
  (path : List ℕ) → (mover : N) →
    (arity : ℕ) →
    (child : Fin (arity + 1) → StochasticGameTree N K) →
      Fin (arity + 1)

/-- The head-selecting policy, useful when player choices are irrelevant. -/
def headPolicy : Policy N K :=
  fun _path _mover arity _child =>
    ⟨0, Nat.zero_lt_succ arity⟩

mutual
  private def compileGameTree : GameTree N K → StochasticGameTree N K
    | GameTree.Leaf payoff => StochasticGameTree.Leaf payoff
    | GameTree.Node mover head tail =>
        let compiledHead := compileGameTree head
        let compiledTail := compileGameTreeList tail
        StochasticGameTree.Player mover compiledTail.length
          (childrenOfList compiledHead compiledTail)

  private def compileGameTreeList : List (GameTree N K) →
      List (StochasticGameTree N K)
    | [] => []
    | head :: tail => compileGameTree head :: compileGameTreeList tail
end

/-- Embed an ordinary no-chance `GameTree` into the stochastic tree layer,
keeping its payoffs. -/
def ofGameTree (tree : GameTree N K) : StochasticGameTree N K :=
  compileGameTree tree

/-- Expected payoff from the node reached at `path` under an
occurrence-sensitive pure policy, by structural recursion on the tree.

A player node follows the policy's choice; a chance node takes the finite
expectation under the constructor's normalized law. The path records the
child index at every player or chance transition. -/
def expectedPayoffFrom [DivisionSemiring K] [CharZero K] (policy : Policy N K) :
    List ℕ → StochasticGameTree N K → N → K
  | _, Leaf p, i => p i
  | path, Player mover arity child, i =>
      expectedPayoffFrom policy
        (path ++ [(policy path mover arity child).1])
        (child (policy path mover arity child)) i
  | path, Chance _ child law, i =>
      (law.atoms.map fun atom =>
        (atom.2 : K) *
          expectedPayoffFrom policy (path ++ [atom.1.1]) (child atom.1) i).sum

section expectedPayoffFrom

variable [DivisionSemiring K] [CharZero K] (policy : Policy N K) (path : List ℕ) (i : N)

/-- `expectedPayoffFrom` at a leaf is its payoff. -/
@[simp]
theorem expectedPayoffFrom_Leaf (p : N → K) :
    expectedPayoffFrom policy path (Leaf p) i = p i := by
  rw [expectedPayoffFrom]

/-- `expectedPayoffFrom` at a player node follows the policy's choice. -/
@[simp]
theorem expectedPayoffFrom_Player (mover : N) (arity : ℕ)
    (child : Fin (arity + 1) → StochasticGameTree N K) :
    expectedPayoffFrom policy path (Player mover arity child) i =
      expectedPayoffFrom policy
        (path ++ [(policy path mover arity child).1])
        (child (policy path mover arity child)) i := by
  rw [expectedPayoffFrom]

/-- `expectedPayoffFrom` at a chance node is the finite expectation of the
children's values under the node's law. -/
@[simp]
theorem expectedPayoffFrom_Chance (arity : ℕ)
    (child : Fin (arity + 1) → StochasticGameTree N K)
    (law : FiniteLaw (Fin (arity + 1))) :
    expectedPayoffFrom policy path (Chance arity child law) i =
      (law.atoms.map fun atom =>
        (atom.2 : K) *
          expectedPayoffFrom policy (path ++ [atom.1.1]) (child atom.1) i).sum := by
  rw [expectedPayoffFrom]

end expectedPayoffFrom

/-- Expected payoff from the root under an occurrence-sensitive pure policy.
This is the untruncated value; `expectedPayoffAtFuel` evaluates it at a
bounded horizon. -/
def expectedPayoff [DivisionSemiring K] [CharZero K] (policy : Policy N K)
    (g : StochasticGameTree N K) (i : N) : K :=
  expectedPayoffFrom policy [] g i

/-- Fuel-bounded expected payoff under an occurrence-sensitive pure policy.

This is the bridge to bounded execution: each player or chance transition and
each leaf consumes one unit of fuel, and the value is zero when fuel runs out
before a leaf is reached. With at least `depth g` fuel it equals
`expectedPayoffFrom` (`expectedPayoffWithFuel_eq_expectedPayoffFrom`). -/
def expectedPayoffWithFuel [DivisionSemiring K] [CharZero K] (fuel : ℕ) (policy : Policy N K)
    (path : List ℕ) (g : StochasticGameTree N K) (i : N) : K :=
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
            (atom.2 : K) *
              expectedPayoffWithFuel n policy
                (path ++ [atom.1.1]) (child atom.1) i).sum

/-- Expected payoff from the root at an explicit finite horizon.

The horizon specifies the truncation, with zero payoff when fuel runs out
before a leaf. An arbitrary supplied horizon need not reach every leaf;
`expectedPayoffAtFuel_eq_expectedPayoff` shows that every horizon of at least
`depth g` gives the untruncated value `expectedPayoff`. -/
def expectedPayoffAtFuel [DivisionSemiring K] [CharZero K] (fuel : ℕ) (policy : Policy N K)
    (g : StochasticGameTree N K) (i : N) : K :=
  expectedPayoffWithFuel fuel policy [] g i

/-- The number of nodes on a longest root-to-leaf path. A leaf has depth one,
and an internal node adds one to the largest depth of its children. -/
def depth : StochasticGameTree N K → ℕ
  | Leaf _ => 1
  | Player _ arity child =>
      (Finset.univ.sup fun index : Fin (arity + 1) => depth (child index)) + 1
  | Chance arity child _ =>
      (Finset.univ.sup fun index : Fin (arity + 1) => depth (child index)) + 1

/-- Every horizon of at least `depth g` reaches every leaf, so the fuel-bounded
evaluator agrees with the untruncated one. -/
theorem expectedPayoffWithFuel_eq_expectedPayoffFrom [DivisionSemiring K] [CharZero K]
    (policy : Policy N K) (i : N) :
    ∀ (g : StochasticGameTree N K) {fuel : ℕ} (path : List ℕ),
      depth g ≤ fuel →
        expectedPayoffWithFuel fuel policy path g i =
          expectedPayoffFrom policy path g i := by
  intro g
  induction g with
  | Leaf payoff =>
      intro fuel path hfuel
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
      rfl
  | Player mover arity child ih =>
      intro fuel path hfuel
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hfuel)
      simp only [depth, Nat.add_le_add_iff_right] at hfuel
      simp only [expectedPayoffWithFuel, expectedPayoffFrom_Player]
      exact ih _ _ ((Finset.le_sup (f := fun index => depth (child index))
        (Finset.mem_univ _)).trans hfuel)
  | Chance arity child law ih =>
      intro fuel path hfuel
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hfuel)
      simp only [depth, Nat.add_le_add_iff_right] at hfuel
      simp only [expectedPayoffWithFuel, expectedPayoffFrom_Chance]
      congr 1
      refine List.map_congr_left fun atom _ => ?_
      rw [ih atom.1 _ ((Finset.le_sup (f := fun index => depth (child index))
        (Finset.mem_univ _)).trans hfuel)]

/-- Every horizon of at least `depth g` reaches every leaf, so the truncated
value no longer depends on the horizon. -/
theorem expectedPayoffWithFuel_eq_of_depth_le [DivisionSemiring K] [CharZero K]
    (policy : Policy N K) (i : N) (g : StochasticGameTree N K) {fuel fuel' : ℕ}
    (path : List ℕ) (hfuel : depth g ≤ fuel) (hfuel' : depth g ≤ fuel') :
    expectedPayoffWithFuel fuel policy path g i =
      expectedPayoffWithFuel fuel' policy path g i := by
  rw [expectedPayoffWithFuel_eq_expectedPayoffFrom policy i g path hfuel,
    expectedPayoffWithFuel_eq_expectedPayoffFrom policy i g path hfuel']

/-- A horizon of at least `depth g` computes the untruncated expected payoff. -/
theorem expectedPayoffAtFuel_eq_expectedPayoff [DivisionSemiring K] [CharZero K]
    (policy : Policy N K) {g : StochasticGameTree N K} {fuel : ℕ}
    (hfuel : depth g ≤ fuel) (i : N) :
    expectedPayoffAtFuel fuel policy g i = expectedPayoff policy g i :=
  expectedPayoffWithFuel_eq_expectedPayoffFrom policy i g [] hfuel

/-! ### Embedding no-chance trees -/

/-- A leaf embeds as a leaf with the same payoff. -/
@[simp]
theorem ofGameTree_Leaf (p : N → K) :
    ofGameTree (GameTree.Leaf p) = Leaf p := by
  simp [ofGameTree, compileGameTree]

private theorem compileGameTreeList_eq_map (t : List (GameTree N K)) :
    compileGameTreeList t = t.map ofGameTree := by
  induction t with
  | nil => simp [compileGameTreeList]
  | cons head tail ih => simp [compileGameTreeList, ih, ofGameTree]

/-- A node embeds as a player node whose children are the embedded children. -/
theorem ofGameTree_Node (m : N) (h : GameTree N K) (t : List (GameTree N K)) :
    ofGameTree (GameTree.Node m h t) =
      Player m (t.map ofGameTree).length
        (childrenOfList (ofGameTree h) (t.map ofGameTree)) := by
  show compileGameTree (GameTree.Node m h t) = _
  rw [compileGameTree, compileGameTreeList_eq_map]
  rfl

/-- The child occurrences of an embedded node are the embedded children. -/
theorem childrenOfList_ofGameTree (h : GameTree N K) (t : List (GameTree N K))
    (j : Fin ((t.map ofGameTree).length + 1)) :
    childrenOfList (ofGameTree h) (t.map ofGameTree) j =
      ofGameTree ((h :: t).get (Fin.cast (by simp) j)) := by
  obtain ⟨_ | index, hindex⟩ := j
  · rfl
  · simp [childrenOfList]

/-- Read an occurrence-sensitive policy on stochastic trees as a
position-indexed strategy on no-chance trees, through `ofGameTree`. -/
def Policy.toPositional (policy : Policy N K) : GameTree.PositionalStrategy N K :=
  fun path m h t =>
    Fin.cast (by rw [List.length_cons, List.length_map])
      (policy path m (t.map ofGameTree).length
        (childrenOfList (ofGameTree h) (t.map ofGameTree)))

/-- **Embedding correctness.** On an embedded no-chance tree, the expected
payoff under a policy is the outcome of the policy read as a position-indexed
strategy, from every position. -/
theorem expectedPayoffFrom_ofGameTree [DivisionSemiring K] [CharZero K] (policy : Policy N K)
    (g : GameTree N K) (path : List ℕ) (i : N) :
    expectedPayoffFrom policy path (ofGameTree g) i =
      GameTree.positionalOutcome policy.toPositional path g i := by
  induction g using GameTree.strong_induction generalizing path with
  | base u => simp
  | step m h t ih =>
      rw [ofGameTree_Node, expectedPayoffFrom_Player, GameTree.positionalOutcome_Node,
        childrenOfList_ofGameTree]
      exact ih _ (List.get_mem _ _) _

/-- **Embedding correctness at the root.** -/
theorem expectedPayoff_ofGameTree [DivisionSemiring K] [CharZero K] (policy : Policy N K)
    (g : GameTree N K) (i : N) :
    expectedPayoff policy (ofGameTree g) i =
      GameTree.positionalOutcome policy.toPositional [] g i :=
  expectedPayoffFrom_ofGameTree policy g [] i

/-- The fair law on the two children of a binary chance node. -/
def fairCoinLaw : FiniteLaw (Fin 2) where
  atoms := [(0, 1 / 2), (1, 1 / 2)]
  normalized := by norm_num

/-- A one-step fair coin: player `0` wins on heads and player `1` on tails. -/
def fairCoinGame [Zero K] [One K] : StochasticGameTree (Fin 2) K :=
  Chance 1 (fun side => Leaf fun i => if i = side then 1 else 0) fairCoinLaw

/-- Player `0` wins the fair coin with probability one half, with rational
payoffs. The kernel evaluates the expectation directly. -/
theorem fairCoin_expected_player0 :
    expectedPayoff (headPolicy : Policy (Fin 2) ℚ) fairCoinGame 0 = 1 / 2 := by
  decide +kernel

/-- Player `0` wins the fair coin with probability one half, with real
payoffs. -/
theorem fairCoin_expected_player0_real :
    expectedPayoff (headPolicy : Policy (Fin 2) ℝ) fairCoinGame 0 = 1 / 2 := by
  norm_num [expectedPayoff, fairCoinGame, fairCoinLaw]

end StochasticGameTree
