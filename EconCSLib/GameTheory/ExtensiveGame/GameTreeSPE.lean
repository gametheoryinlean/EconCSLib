/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.BackwardInduction

/-!
# EconCSLib.GameTheory.ExtensiveGame.GameTreeSPE

Strategies, outcomes, and **Kuhn's theorem** on `GameTree N U`:
every finite perfect-information game without chance has a
subgame-perfect equilibrium, obtainable via backward induction.

## Structural strategies

A `GameTree.Strategy` is *structural*: it chooses a child from the node value
`(mover, head, tail)` alone, so equal subtrees at different positions of a game
receive the same choice. Read as a position-independent strategy on a fixed
root, subgame perfection in this module is ordinary subgame perfection:
`GameTree.Strategy.RealizedBy.isSubgamePerfectOn_iff` in
`ExtensiveGame/GameTreePositional.lean` proves that the root-scoped predicate
`IsSubgamePerfectOn σ g` holds exactly when every position-indexed reading of
`σ` is a standard subgame-perfect equilibrium of `g`, against arbitrary
history-dependent deviations. The structural subgame-perfect strategies are
therefore a subset of the standard ones; a standard equilibrium that chooses
different child values at two equal subtrees has no structural counterpart.
Different indices that select equal child values can realize the same strategy.

`IsSubgamePerfect σ` asks for the same optimality at every tree simultaneously,
which is the uniform form produced by backward induction.

## Minimal assumptions

The structural notions use only `[TotalPreorder U]`.
The backward-induction selector in `ExtensiveGame/BackwardInduction.lean` uses
`[DecidableLE U]` to compute each choice. The existence proof supplies
classical decidability when the caller has no such instance.

## Main definitions

* `GameTree.Strategy` — a structural pure strategy: a subtype-bundled
  child-selector at every possible `(mover, head, tail)`.
* `GameTree.outcome` — the terminal payoff reached when following a strategy.
* `GameTree.optStrategy` — the canonical backward-induction strategy (picks
  a child whose value attains the backward-induction max for the node's mover).
* `GameTree.IVariant` — two strategies differ only at nodes whose mover is `i`.
* `GameTree.IsSubgamePerfect` — no unilateral deviation of any player improves
  their payoff at any tree.

## Main results

* `outcome_optStrategy_eq_value` — outcome of `optStrategy` is the BI value.
* `optStrategy_isSubgamePerfect` — the backward-induction strategy `optStrategy`
  is subgame-perfect (the substantive theorem).
* `Kuhn_exists_SPE` — existence form: there is a structural strategy that is
  subgame-perfect at every finite perfect-information game.

## A note on the name "Kuhn"

"Kuhn's theorem" here means the **backward-induction / SPE-existence** theorem
(Kuhn 1953). It is distinct from the *other* result also called Kuhn's theorem —
the equivalence of mixed and behavioral strategies under perfect recall — whose
infrastructure lives in `ExtensiveGame/BehaviorStrategy.lean`. Do not conflate
the two.

## References

* [MSZ, Ch. 3] Maschler, Solan, Zamir, *Game Theory* (Cambridge, 2013) —
  backward induction on finite perfect-information games.
* Kuhn, H. W. (1953), "Extensive Games and the Problem of Information," in
  *Contributions to the Theory of Games, Vol. II*.
-/

@[expose] public section

namespace GameTree

variable {N U : Type*} [TotalPreorder U]

/-! ### Strategies -/

/-- A structural pure strategy for the entire game tree: at every possible node
    context `(mover, head, tail)`, specify one child (bundled with its
    membership proof).

    Note: a single `Strategy` covers all players. Player-`i` "strategies"
    are conceptualized as the restriction to nodes where `mover = i`.
    The choice depends only on the node value, so equal subtrees at different
    positions of a game receive the same choice. -/
def Strategy (N U : Type*) : Type _ :=
  (m : N) → (h : GameTree N U) → (t : List (GameTree N U)) →
    { c : GameTree N U // c ∈ h :: t }

/-- The outcome (terminal payoff vector) of playing strategy `σ` starting
    from game tree `g`. Walks down the tree, using `σ` to pick a child at
    each `Node`, until a `Leaf` is reached. -/
def outcome (σ : Strategy N U) : GameTree N U → (N → U)
  | Leaf p => p
  | Node m h t => outcome σ (σ m h t).val
termination_by g => g.size
decreasing_by
  have hmem := (σ m h t).property
  exact size_mem_children_lt m h t (by simpa [children] using hmem)

omit [TotalPreorder U] in
@[simp]
theorem outcome_Leaf (σ : Strategy N U) (p : N → U) :
    outcome σ (Leaf p) = p := by
  rw [outcome]

omit [TotalPreorder U] in
@[simp]
theorem outcome_Node (σ : Strategy N U) (m : N) (h : GameTree N U)
    (t : List (GameTree N U)) :
    outcome σ (Node m h t) = outcome σ (σ m h t).val := by
  rw [outcome]

omit [TotalPreorder U] in
/-- The outcome from `c` depends only on the strategy at nodes whose size is
at most that of `c`. -/
theorem outcome_congr_of_size (c : GameTree N U) :
    ∀ σ₁ σ₂ : Strategy N U,
      (∀ m h t, (Node m h t).size ≤ c.size → σ₁ m h t = σ₂ m h t) →
      outcome σ₁ c = outcome σ₂ c := by
  induction c using GameTree.strong_induction with
  | base u => intro σ₁ σ₂ _; rw [outcome_Leaf, outcome_Leaf]
  | step m h t ih =>
      intro σ₁ σ₂ hagree
      rw [outcome_Node, outcome_Node, hagree m h t (Nat.le_refl _)]
      refine ih _ (σ₂ m h t).property σ₁ σ₂ ?_
      intro m' h' t' hle
      have hlt : (σ₂ m h t).val.size < (Node m h t).size :=
        size_mem_children_lt m h t (by simpa [children] using (σ₂ m h t).property)
      exact hagree m' h' t' (by omega)

/-! ### Backward-induction strategy -/

/-- Applying `value` after selecting the best child is the same finite fold as
selecting the best already-computed child value. -/
private theorem value_argMaxOn_child
    [DecidableLE U] (m : N) (h : GameTree N U)
    (t : List (GameTree N U)) :
    value (List.argMaxOn (fun child => (value child) m) h t) =
      List.argMaxOn (fun childValue => childValue m)
        (value h) (t.map value) := by
  simp only [List.argMaxOn]
  induction t generalizing h with
  | nil =>
      rfl
  | cons child tail ih =>
      simp only [List.foldl_cons, List.map_cons]
      by_cases hle : (value h) m ≤ (value child) m
      · simp only [hle, ite_true]
        exact ih child
      · simp only [hle, ite_false]
        exact ih h

/-- The canonical executable backward-induction strategy: at each node, pick
the child maximizing the mover's coordinate.  The child and its membership
proof are produced by the same finite `argMaxOn` fold used by `value`; no
existence theorem or classical choice is involved. -/
def optStrategy [DecidableLE U] : Strategy N U := fun m h t =>
  ⟨List.argMaxOn (fun child => (value child) m) h t,
    List.argMaxOn_mem (fun child => (value child) m) h t⟩

/-- At a node, the `optStrategy` picks a child whose value equals the node's value. -/
theorem value_optStrategy_eq [DecidableLE U] (m : N) (h : GameTree N U)
    (t : List (GameTree N U)) :
    value (optStrategy m h t).val = value (Node m h t) :=
  by
    change
      value (List.argMaxOn (fun child => (value child) m) h t) =
        value (Node m h t)
    rw [value_Node, valueList_eq_map, value_argMaxOn_child]

/-! ### Strategy deviation -/

/-- Two strategies are `i`-variants if they agree on all nodes NOT owned by `i`.
    I.e., `σ'` is obtained from `σ` by changing only player `i`'s choices. -/
def IVariant (i : N) (σ σ' : Strategy N U) : Prop :=
  ∀ (m : N) (h : GameTree N U) (t : List (GameTree N U)),
    m ≠ i → σ m h t = σ' m h t

omit [TotalPreorder U] in
/-- `IVariant` is reflexive: any strategy is an `i`-variant of itself. -/
theorem IVariant.refl (i : N) (σ : Strategy N U) : IVariant i σ σ :=
  fun _ _ _ _ => rfl

/-! ### Subgame-perfect equilibrium -/

/-- A strategy is **subgame-perfect** (SPE) if, at every tree, no player
    can strictly improve their payoff by a unilateral deviation — i.e., by
    switching to any `i`-variant strategy.

    The quantifier ranges over all trees, so this is uniform subgame
    perfection; `IsSubgamePerfectOn` in `ExtensiveGame/GameTreeNE.lean` is the
    root-scoped form. -/
def IsSubgamePerfect (σ : Strategy N U) : Prop :=
  ∀ (g : GameTree N U) (i : N) (σ' : Strategy N U),
    IVariant i σ σ' → outcome σ' g i ≤ outcome σ g i

/-! ### Kuhn's theorem (main result) -/

/-- **Key lemma**: the outcome of the backward-induction strategy equals
    the backward-induction value vector at every game tree.

    This is the bridge between `value` (defined via argmax) and `outcome`
    (defined via tree traversal). -/
theorem outcome_optStrategy_eq_value [DecidableLE U] (g : GameTree N U) :
    outcome (optStrategy : Strategy N U) g = value g := by
  induction g using GameTree.strong_induction with
  | base p => simp [outcome_Leaf, value_Leaf]
  | step m h t ih =>
      -- outcome optStrategy (Node m h t) = outcome optStrategy (optStrategy m h t).val
      -- By IH on the chosen child: = value (optStrategy m h t).val
      -- By value_optStrategy_eq:   = value (Node m h t)
      rw [outcome_Node]
      have hmem : (optStrategy m h t).val ∈ h :: t := (optStrategy m h t).property
      rw [ih _ hmem]
      exact value_optStrategy_eq m h t

/-- **Optimality of `optStrategy`**: for every subtree `g`, every player `i`,
    and every `i`-variant deviation `σ'`, the deviating outcome is no better
    than `optStrategy`'s outcome at coordinate `i`. This is the SPE property
    spelled out before bundling into existence form. -/
theorem optStrategy_isSubgamePerfect [DecidableLE U] :
    IsSubgamePerfect (optStrategy : Strategy N U) := by
  intro g i σ' hiv
  induction g using GameTree.strong_induction with
  | base p =>
      -- Both outcomes equal `p`; `≤` holds by reflexivity.
      simp [outcome_Leaf]
  | step m h t ih =>
      -- Two subcases depending on whether the mover is the deviating player.
      rw [outcome_Node, outcome_Node]
      by_cases hmi : m = i
      · -- Mover = deviating player. σ' can pick any child c'; optStrategy picks argmax.
        -- Use IH on c' to compare σ' vs optStrategy there, then value_Node_ge.
        have hmem' : (σ' m h t).val ∈ h :: t := (σ' m h t).property
        -- IH on c' gives: outcome σ' c' i ≤ outcome optStrategy c' i
        have h_ih := ih _ hmem'
        -- Bridge: outcome optStrategy c' = value c'
        rw [outcome_optStrategy_eq_value] at h_ih
        -- value c' i ≤ value (Node m h t) i by value_Node_ge
        have h_max : (value (σ' m h t).val) i ≤ (value (Node m h t)) i := by
          subst hmi
          exact value_Node_ge m h t _ hmem'
        -- Right side: outcome optStrategy (optStrategy m h t).val i = value (Node m h t) i
        have h_rhs : outcome optStrategy (optStrategy m h t).val i =
                       (value (Node m h t)) i := by
          rw [outcome_optStrategy_eq_value]
          exact congrArg (· i) (value_optStrategy_eq m h t)
        calc outcome σ' (σ' m h t).val i
            ≤ (value (σ' m h t).val) i := h_ih
          _ ≤ (value (Node m h t)) i := h_max
          _ = outcome optStrategy (optStrategy m h t).val i := h_rhs.symm
      · -- Mover ≠ deviating player: σ' and optStrategy pick the same child.
        have hsame : σ' m h t = optStrategy m h t := (hiv m h t hmi).symm
        rw [hsame]
        -- Apply IH on the shared child
        have hmem : (optStrategy m h t).val ∈ h :: t := (optStrategy m h t).property
        exact ih _ hmem

/-- **Kuhn's theorem** (existence form): there is a structural strategy that
    is subgame-perfect at every finite perfect-information game without
    chance.

    The backward-induction strategy `optStrategy` is such an SPE. -/
theorem Kuhn_exists_SPE : ∃ σ : Strategy N U, IsSubgamePerfect σ := by
  classical
  exact ⟨optStrategy, optStrategy_isSubgamePerfect⟩

end GameTree
