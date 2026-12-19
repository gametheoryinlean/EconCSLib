/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.GameTreeNE

/-!
# EconCSLib.GameTheory.ExtensiveGame.GameTreePositional

Position-indexed pure strategies on `GameTree N U`, standard Nash equilibrium
and subgame perfection for them, and the bridges to the structural predicates
`GameTree.IsNashEquilibrium` and `GameTree.IsSubgamePerfectOn`.

A `GameTree.Strategy` is structural: it chooses from the node value
`(mover, head, tail)`, so equal subtrees at different positions receive the
same choice. The textbook definition of subgame perfection [MSZ, Ch. 7]
instead lets a strategy choose at each *position*. This module states that
definition and proves that, for a structural strategy read as a
position-independent one, it coincides with `IsSubgamePerfectOn`.

## Positions and deviations

A position is an index path `List ℕ` from the root: `j :: p` enters the
`j`-th child (head first) and continues with `p`. Two equal children of one
node are therefore distinct positions. `GameTree.subtreeAt g p` returns the
subtree of `g` at `p`, if the path exists; `Subtree.of_subtreeAt` and
`Subtree.exists_subtreeAt` relate it to the value-based `GameTree.Subtree`.

A `GameTree.PositionalStrategy` picks a child index from the position and the
node. Deviations are arbitrary positional strategies, so they may depend on
the whole history. A unilateral deviation of player `i`
(`GameTree.PositionalIVariantOn g i τ τ'`) is constrained only at the
positions of the root `g` owned by other players; nothing is required off
`g`. `GameTree.IsStandardNashEquilibrium τ g` asks that no player gains at the
root by such a deviation, and `GameTree.IsStandardSubgamePerfect τ g` asks
this at every position of `g`; only weak inequalities are used.

## Main definitions

* `GameTree.subtreeAt` — the subtree at an index path.
* `GameTree.PositionalStrategy` — a position-indexed pure strategy profile.
* `GameTree.positionalOutcome` — the leaf reached from a position.
* `GameTree.PositionalIVariantOn` — a unilateral deviation on a root.
* `GameTree.IsStandardNashEquilibrium` — standard pure Nash equilibrium.
* `GameTree.IsStandardSubgamePerfect` — standard pure subgame perfection.
* `GameTree.Strategy.RealizedBy` — a positional strategy choosing, at every
  position, an index that carries the structural strategy's chosen child.
* `GameTree.DeviationReach` — the outcomes player `i` can force against a
  structural strategy by choosing freely at own nodes.

## Main results

* `GameTree.IsStandardSubgamePerfect.toStandardNashEquilibrium` — a standard
  subgame-perfect equilibrium is a standard Nash equilibrium.
* `GameTree.Strategy.exists_realizedBy` — every structural strategy is
  realized by a positional one.
* `GameTree.Strategy.RealizedBy.isSubgamePerfectOn_iff` — for every
  realization `τ` of `σ`, `IsSubgamePerfectOn σ g ↔ IsStandardSubgamePerfect τ g`.
* `GameTree.Strategy.RealizedBy.isNashEquilibrium_iff` — for every
  realization `τ` of `σ`, `IsNashEquilibrium σ g ↔ IsStandardNashEquilibrium τ g`.
* `GameTree.Kuhn_exists_standardSPE`, `GameTree.Kuhn_exists_standardNE` —
  every finite perfect-information game without chance has a standard pure
  subgame-perfect equilibrium, hence a standard pure Nash equilibrium.

## Structural equilibria are a strict subset

The SPE bridge shows that structural subgame-perfect strategies are standard
subgame-perfect equilibria. The converse fails: a standard equilibrium that
selects unequal child trees at two equal subtrees cannot be structural.
Distinct indices carrying the same child are allowed. With ties
this can exclude equilibrium outcomes. For an informal example with players
`1, 2, 3` and payoff vectors written in that order, let
`S = Node 2 (Leaf (2,0,0)) [Leaf (0,0,2)]`, `T = Node 3 S [Leaf (1,0,1)]` and
`g = Node 1 S [T]`. Player 2 is indifferent in `S`. If player 2 chooses
`(0,0,2)` in the first copy of `S` and `(2,0,0)` in the copy inside `T`,
player 3 leaves `T` for `(1,0,1)` and player 1 enters `T`: a standard
subgame-perfect equilibrium with outcome `(1,0,1)`. A structural strategy
makes the same choice in both copies, and its subgame-perfect outcomes are
only `(2,0,0)` and `(0,0,2)`. This example is checked by hand, not in Lean.

## Implementation notes

The positional reading of a structural strategy needs an index of the chosen
child, which is obtained by choice. The module therefore states the bridge for
every positional strategy satisfying `Strategy.RealizedBy` and obtains one with
the theorem `Strategy.exists_realizedBy`; it defines no noncomputable
declaration.

## References

* [MSZ, Ch. 7] Maschler, Solan, Zamir, *Game Theory* (Cambridge, 2013) —
  subgame-perfect equilibrium.
* Kuhn, H. W. (1953), "Extensive Games and the Problem of Information," in
  *Contributions to the Theory of Games, Vol. II*.
-/

@[expose] public section

namespace GameTree

variable {N U : Type*}

/-! ### Positions -/

/-- The subtree of `g` at the index path `p`, or `none` if `p` leaves the
tree. The index `j` selects the `j`-th child of `h :: t`. -/
def subtreeAt : GameTree N U → List ℕ → Option (GameTree N U)
  | g, [] => some g
  | Leaf _, _ :: _ => none
  | Node _ h t, j :: p =>
      match (h :: t)[j]? with
      | none => none
      | some c => subtreeAt c p

/-- The empty path stays at the root. -/
@[simp]
theorem subtreeAt_nil (g : GameTree N U) : subtreeAt g [] = some g := by
  cases g <;> rfl

/-- No path leaves a leaf. -/
@[simp]
theorem subtreeAt_Leaf_cons (u : N → U) (j : ℕ) (p : List ℕ) :
    subtreeAt (Leaf u) (j :: p) = none := rfl

/-- A nonempty path enters the indexed child, if it exists, and continues. -/
@[simp]
theorem subtreeAt_Node_cons (m : N) (h : GameTree N U) (t : List (GameTree N U))
    (j : ℕ) (p : List ℕ) :
    subtreeAt (Node m h t) (j :: p) =
      ((h :: t)[j]?).bind fun c => subtreeAt c p := by
  simp only [subtreeAt]
  cases (h :: t)[j]? <;> rfl

/-- Following `p ++ q` is following `p`, then `q` from the subtree reached. -/
theorem subtreeAt_append (g : GameTree N U) (p q : List ℕ) :
    subtreeAt g (p ++ q) = (subtreeAt g p).bind (fun s => subtreeAt s q) := by
  induction p generalizing g with
  | nil => simp [subtreeAt]
  | cons j p ih =>
      cases g with
      | Leaf u => simp [subtreeAt]
      | Node m h t =>
          simp only [List.cons_append, subtreeAt]
          cases hj : (h :: t)[j]? with
          | none => simp
          | some c => simpa using ih c

/-- Extending a position at a node by a child index reaches that child. -/
theorem subtreeAt_snoc {g : GameTree N U} {p : List ℕ} {m : N}
    {h : GameTree N U} {t : List (GameTree N U)}
    (hp : subtreeAt g p = some (Node m h t)) (j : Fin (h :: t).length) :
    subtreeAt g (p ++ [j.val]) = some ((h :: t).get j) := by
  rw [subtreeAt_append, hp]
  simp only [Option.bind_some, subtreeAt]
  have hj : (h :: t)[j.val]? = some ((h :: t).get j) := by
    simp
  rw [hj]

/-- The tree at any position of `g` is a subtree of `g`. -/
theorem Subtree.of_subtreeAt {g s : GameTree N U} {p : List ℕ}
    (hp : subtreeAt g p = some s) : Subtree s g := by
  induction p generalizing g with
  | nil =>
      simp only [subtreeAt, Option.some.injEq] at hp
      subst hp
      exact Subtree.refl _
  | cons j p ih =>
      cases g with
      | Leaf u => simp [subtreeAt] at hp
      | Node m h t =>
          simp only [subtreeAt] at hp
          cases hj : (h :: t)[j]? with
          | none => simp [hj] at hp
          | some c =>
              simp only [hj] at hp
              have hc : c ∈ h :: t := List.mem_of_getElem? hj
              exact (ih hp).trans (Subtree.child_mem m h t hc)

/-- Every subtree of `g` occurs at some position of `g`. -/
theorem Subtree.exists_subtreeAt {g s : GameTree N U} (hs : Subtree s g) :
    ∃ p, subtreeAt g p = some s := by
  induction hs with
  | refl => exact ⟨[], rfl⟩
  | inHead m h t _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨0 :: p, by simpa [subtreeAt] using hp⟩
  | @inTail m h t c hmem _ ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨n, hn, hget⟩ := List.getElem_of_mem hmem
      refine ⟨(n + 1) :: p, ?_⟩
      have hc : (h :: t)[n + 1]? = some c := by
        simp [List.getElem?_eq_getElem hn, hget]
      simp only [subtreeAt, hc]
      exact hp

/-! ### Positional strategies -/

/-- A position-indexed pure strategy profile: at the node `Node m h t` reached
at position `p`, choose a child index. Unlike `GameTree.Strategy`, equal
subtrees at different positions may receive different choices, and a single
function covers all players. -/
def PositionalStrategy (N U : Type*) : Type _ :=
  List ℕ → (m : N) → (h : GameTree N U) → (t : List (GameTree N U)) →
    Fin (h :: t).length

/-- The terminal payoff reached by following `τ` from the tree `g` held at
position `p`. -/
def positionalOutcome (τ : PositionalStrategy N U) (p : List ℕ)
    (g : GameTree N U) : N → U :=
  match g with
  | Leaf u => u
  | Node m h t =>
      positionalOutcome τ (p ++ [(τ p m h t).val]) ((h :: t).get (τ p m h t))
termination_by g.size
decreasing_by
  exact size_mem_children_lt m h t (by simp [children])

@[simp]
theorem positionalOutcome_Leaf (τ : PositionalStrategy N U) (p : List ℕ)
    (u : N → U) : positionalOutcome τ p (Leaf u) = u := by
  rw [positionalOutcome]

theorem positionalOutcome_Node (τ : PositionalStrategy N U) (p : List ℕ)
    (m : N) (h : GameTree N U) (t : List (GameTree N U)) :
    positionalOutcome τ p (Node m h t) =
      positionalOutcome τ (p ++ [(τ p m h t).val]) ((h :: t).get (τ p m h t)) := by
  rw [positionalOutcome]

/-- `τ'` is a unilateral deviation of player `i` from `τ` on the root `g`:
the two strategies agree at every position of `g` whose mover is not `i`.
Nothing is required at positions outside `g`. -/
def PositionalIVariantOn (g : GameTree N U) (i : N)
    (τ τ' : PositionalStrategy N U) : Prop :=
  ∀ (p : List ℕ) (m : N) (h : GameTree N U) (t : List (GameTree N U)),
    subtreeAt g p = some (Node m h t) → m ≠ i → τ p m h t = τ' p m h t

/-- Every positional strategy is a unilateral deviation from itself. -/
theorem PositionalIVariantOn.refl (g : GameTree N U) (i : N)
    (τ : PositionalStrategy N U) : PositionalIVariantOn g i τ τ :=
  fun _ _ _ _ _ _ => rfl

/-- Standard pure subgame perfection of `τ` on the root `g`: at every position
of `g`, no player gains by a history-dependent unilateral deviation.

The condition is stated with `≤`, like `IsSubgamePerfectOn`. For a total
preorder this says that no deviation is strictly better; the bridge theorems
assume `[TotalPreorder U]`. -/
def IsStandardSubgamePerfect [Preorder U] (τ : PositionalStrategy N U)
    (g : GameTree N U) : Prop :=
  ∀ (p : List ℕ) (s : GameTree N U), subtreeAt g p = some s →
    ∀ (i : N) (τ' : PositionalStrategy N U), PositionalIVariantOn g i τ τ' →
      positionalOutcome τ' p s i ≤ positionalOutcome τ p s i

/-- Standard pure Nash equilibrium of `τ` on the root `g`: no player gains at
the root by a history-dependent unilateral deviation. As for
`IsStandardSubgamePerfect`, the condition is stated with `≤`. -/
def IsStandardNashEquilibrium [Preorder U] (τ : PositionalStrategy N U)
    (g : GameTree N U) : Prop :=
  ∀ (i : N) (τ' : PositionalStrategy N U), PositionalIVariantOn g i τ τ' →
    positionalOutcome τ' [] g i ≤ positionalOutcome τ [] g i

/-- **SPE implies NE** for position-indexed strategies: the root is a
position of `g`. -/
theorem IsStandardSubgamePerfect.toStandardNashEquilibrium [Preorder U]
    {τ : PositionalStrategy N U} {g : GameTree N U}
    (hτ : IsStandardSubgamePerfect τ g) : IsStandardNashEquilibrium τ g :=
  fun i τ' hv => hτ [] g rfl i τ' hv

/-! ### Reading a structural strategy positionally -/

/-- `τ` realizes the structural strategy `σ`: at every position and node it
picks an index carrying the child chosen by `σ`. When a node has equal
children, several realizations exist. -/
def Strategy.RealizedBy (σ : Strategy N U) (τ : PositionalStrategy N U) :
    Prop :=
  ∀ p m h t, (h :: t).get (τ p m h t) = (σ m h t).val

/-- Every structural strategy is realized by some positional strategy. -/
theorem Strategy.exists_realizedBy (σ : Strategy N U) :
    ∃ τ : PositionalStrategy N U, σ.RealizedBy τ := by
  have hidx : ∀ (m : N) (h : GameTree N U) (t : List (GameTree N U)),
      ∃ j : Fin (h :: t).length, (h :: t).get j = (σ m h t).val :=
    fun m h t => List.mem_iff_get.mp (σ m h t).property
  exact ⟨fun _ m h t => Classical.choose (hidx m h t),
    fun _ m h t => Classical.choose_spec (hidx m h t)⟩

/-- A realization of `σ` produces the structural outcome from every position. -/
theorem Strategy.RealizedBy.positionalOutcome_eq {σ : Strategy N U}
    {τ : PositionalStrategy N U} (hτ : σ.RealizedBy τ) (g : GameTree N U) :
    ∀ p, positionalOutcome τ p g = outcome σ g := by
  induction g using GameTree.strong_induction with
  | base u => intro p; rw [positionalOutcome_Leaf, outcome_Leaf]
  | step m h t ih =>
      intro p
      rw [positionalOutcome_Node, outcome_Node, hτ p m h t]
      exact ih _ (σ m h t).property _

/-! ### Outcomes reachable by unilateral deviations -/

/-- `DeviationReach σ i s o`: player `i` can reach the leaf payoff `o` from `s`
by choosing freely at own nodes while every other mover follows `σ`. -/
inductive DeviationReach (σ : Strategy N U) (i : N) :
    GameTree N U → (N → U) → Prop
  | leaf (u : N → U) : DeviationReach σ i (Leaf u) u
  | other {m : N} {h : GameTree N U} {t : List (GameTree N U)} {o : N → U}
      (hm : m ≠ i) (hr : DeviationReach σ i (σ m h t).val o) :
      DeviationReach σ i (Node m h t) o
  | own {h : GameTree N U} {t : List (GameTree N U)} {c : GameTree N U}
      {o : N → U} (hc : c ∈ h :: t) (hr : DeviationReach σ i c o) :
      DeviationReach σ i (Node i h t) o

/-- Every positional unilateral deviation from a realization of `σ` produces
an outcome that player `i` can reach against `σ`. -/
theorem Strategy.RealizedBy.deviationReach {σ : Strategy N U}
    {τ : PositionalStrategy N U} (hτ : σ.RealizedBy τ) {g : GameTree N U}
    {i : N} {τ' : PositionalStrategy N U} (hv : PositionalIVariantOn g i τ τ')
    (s : GameTree N U) :
    ∀ p, subtreeAt g p = some s →
      DeviationReach σ i s (positionalOutcome τ' p s) := by
  induction s using GameTree.strong_induction with
  | base u => intro p _; rw [positionalOutcome_Leaf]; exact DeviationReach.leaf u
  | step m h t ih =>
      intro p hp
      rw [positionalOutcome_Node]
      have hrec := ih _ (List.get_mem _ _) _ (subtreeAt_snoc hp (τ' p m h t))
      by_cases hm : m = i
      · subst hm
        exact DeviationReach.own (List.get_mem _ _) hrec
      · refine DeviationReach.other hm ?_
        have heq : (h :: t).get (τ' p m h t) = (σ m h t).val := by
          rw [← hv p m h t hp hm, hτ p m h t]
        rw [← heq]
        exact hrec

/-- Every outcome player `i` can reach against `σ` is the outcome of a
structural `i`-variant of `σ`. The play visits subtrees of strictly
decreasing size, so its nodes are pairwise distinct as values and a
structural strategy can follow it. -/
theorem DeviationReach.exists_iVariant {σ : Strategy N U} {i : N}
    {s : GameTree N U} {o : N → U} (hr : DeviationReach σ i s o) :
    ∃ σ' : Strategy N U, IVariant i σ σ' ∧ outcome σ' s = o := by
  classical
  induction hr with
  | leaf u => exact ⟨σ, IVariant.refl i σ, outcome_Leaf σ u⟩
  | @other m h t o hm _ ih =>
      obtain ⟨σ', hiv, hout⟩ := ih
      refine ⟨σ', hiv, ?_⟩
      rw [outcome_Node, ← hiv m h t hm]
      exact hout
  | @own h t c o hc _ ih =>
      obtain ⟨σ'', hiv, hout⟩ := ih
      let σ' : Strategy N U := fun m' h' t' =>
        if hEq : m' = i ∧ h' = h ∧ t' = t then
          ⟨c, by obtain ⟨_, rfl, rfl⟩ := hEq; exact hc⟩
        else σ'' m' h' t'
      have hlt : c.size < (Node i h t).size :=
        size_mem_children_lt i h t (by simpa [children] using hc)
      refine ⟨σ', ?_, ?_⟩
      · intro m' h' t' hm'
        have hne : ¬ (m' = i ∧ h' = h ∧ t' = t) := fun hEq => hm' hEq.1
        simp only [σ', hne, ↓reduceDIte]
        exact hiv m' h' t' hm'
      · have hnode : outcome σ' (Node i h t) = outcome σ' c := by
          rw [outcome_Node]
          simp [σ']
        rw [hnode, ← hout]
        refine outcome_congr_of_size c σ' σ'' ?_
        intro m' h' t' hle
        have hne : ¬ (m' = i ∧ h' = h ∧ t' = t) := by
          rintro ⟨rfl, rfl, rfl⟩
          omega
        simp only [σ', hne, ↓reduceDIte]

/-- A positional unilateral deviation from a realization of `σ`, followed from
any position of `g`, has the outcome of a structural `i`-variant of `σ`. -/
theorem Strategy.RealizedBy.exists_iVariant_of_positionalIVariantOn
    {σ : Strategy N U} {τ : PositionalStrategy N U} (hτ : σ.RealizedBy τ)
    {g : GameTree N U} {i : N} {τ' : PositionalStrategy N U}
    (hv : PositionalIVariantOn g i τ τ') {p : List ℕ} {s : GameTree N U}
    (hp : subtreeAt g p = some s) :
    ∃ σ' : Strategy N U, IVariant i σ σ' ∧ outcome σ' s = positionalOutcome τ' p s :=
  (hτ.deviationReach hv s p hp).exists_iVariant

/-- Every structural `i`-variant `σ'` of `σ` is realized by a positional
unilateral deviation of `i` from any realization of `σ`, on every root. -/
theorem Strategy.RealizedBy.exists_positionalIVariantOn_of_iVariant
    {σ σ' : Strategy N U} {τ : PositionalStrategy N U} (hτ : σ.RealizedBy τ)
    {i : N} (hiv : IVariant i σ σ') :
    ∃ τ' : PositionalStrategy N U, σ'.RealizedBy τ' ∧
      ∀ g : GameTree N U, PositionalIVariantOn g i τ τ' := by
  classical
  obtain ⟨τσ', hτσ'⟩ := σ'.exists_realizedBy
  refine ⟨fun q m h t => if m = i then τσ' q m h t else τ q m h t, ?_, ?_⟩
  · intro q m h t
    by_cases hm : m = i
    · simp only [hm, ite_true]
      exact hτσ' q i h t
    · simp only [hm, ite_false]
      rw [hτ q m h t, hiv m h t hm]
  · intro g q m h t _ hm
    simp only [hm, ite_false]

/-! ### The bridge -/

variable [TotalPreorder U]

/-- **Structural and standard subgame perfection agree.** For every
positional realization `τ` of the structural strategy `σ`, root-scoped
structural subgame perfection of `σ` on `g` is exactly standard subgame
perfection of `τ` on `g`, against arbitrary history-dependent deviations. -/
theorem Strategy.RealizedBy.isSubgamePerfectOn_iff {σ : Strategy N U}
    {τ : PositionalStrategy N U} (hτ : σ.RealizedBy τ) {g : GameTree N U} :
    IsSubgamePerfectOn σ g ↔ IsStandardSubgamePerfect τ g := by
  constructor
  · intro hσ p s hp i τ' hv
    obtain ⟨σ', hiv, hout⟩ := hτ.exists_iVariant_of_positionalIVariantOn hv hp
    rw [hτ.positionalOutcome_eq, ← hout]
    exact hσ s (Subtree.of_subtreeAt hp) i σ' hiv
  · intro hstd s hs i σ' hiv
    obtain ⟨p, hp⟩ := Subtree.exists_subtreeAt hs
    obtain ⟨τ', hτ', hv⟩ := hτ.exists_positionalIVariantOn_of_iVariant hiv
    have hle := hstd p s hp i τ' (hv g)
    rwa [hτ'.positionalOutcome_eq, hτ.positionalOutcome_eq] at hle

/-- **Structural and standard Nash equilibrium agree.** For every positional
realization `τ` of the structural strategy `σ`, `σ` is a Nash equilibrium of
`g` against structural deviations exactly when `τ` is a standard Nash
equilibrium of `g` against history-dependent deviations. -/
theorem Strategy.RealizedBy.isNashEquilibrium_iff {σ : Strategy N U}
    {τ : PositionalStrategy N U} (hτ : σ.RealizedBy τ) {g : GameTree N U} :
    IsNashEquilibrium σ g ↔ IsStandardNashEquilibrium τ g := by
  constructor
  · intro hσ i τ' hv
    obtain ⟨σ', hiv, hout⟩ := hτ.exists_iVariant_of_positionalIVariantOn hv
      (p := []) (s := g) rfl
    rw [hτ.positionalOutcome_eq, ← hout]
    exact hσ i σ' hiv
  · intro hstd i σ' hiv
    obtain ⟨τ', hτ', hv⟩ := hτ.exists_positionalIVariantOn_of_iVariant hiv
    have hle := hstd i τ' (hv g)
    rwa [hτ'.positionalOutcome_eq, hτ.positionalOutcome_eq] at hle

/-- **Kuhn's theorem, standard form**: every finite perfect-information game
without chance has a pure subgame-perfect equilibrium in position-indexed
strategies. A realization of the backward-induction strategy is one. -/
theorem Kuhn_exists_standardSPE (g : GameTree N U) :
    ∃ τ : PositionalStrategy N U, IsStandardSubgamePerfect τ g := by
  obtain ⟨σ, hσ⟩ := Kuhn_exists_SPE_on g
  obtain ⟨τ, hτ⟩ := σ.exists_realizedBy
  exact ⟨τ, hτ.isSubgamePerfectOn_iff.mp hσ⟩

/-- **Kuhn's theorem, standard NE form**: every finite perfect-information game
without chance has a pure Nash equilibrium in position-indexed strategies. -/
theorem Kuhn_exists_standardNE (g : GameTree N U) :
    ∃ τ : PositionalStrategy N U, IsStandardNashEquilibrium τ g := by
  obtain ⟨τ, hτ⟩ := Kuhn_exists_standardSPE g
  exact ⟨τ, hτ.toStandardNashEquilibrium⟩

end GameTree
