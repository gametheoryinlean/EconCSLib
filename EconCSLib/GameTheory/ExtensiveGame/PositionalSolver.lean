/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import Mathlib.Order.Bounds.Defs
public import EconCSLib.GameTheory.ExtensiveGame.GameTreePositional

/-!
# Executable positional backward induction

A node with children of equal value can have several optimal moves.
`GameTree.optPositionalStrategy` returns the last maximizing child index, even
when two children are identical. It computes each child's score once and
uses a total preorder with decidable comparison of utilities.

`GameTree.optPositionalStrategy_isGreatest` proves this tie rule.
`GameTree.optStrategy_realizedBy_optPositionalStrategy` identifies the selected
child with that of structural backward induction. The positional SPE bridge
then proves optimality against history-dependent deviations at every position.
-/

@[expose] public section

namespace GameTree

variable {N U : Type*} [TotalPreorder U] [DecidableLE U]

/-- Select the last child maximizing the mover's backward-induction payoff.
The path is unused because the subtree determines all continuation values. -/
def optPositionalStrategy : PositionalStrategy N U :=
  fun _ m h t =>
    (List.argMaxOn Prod.snd (0, value h m)
      (t.mapFinIdx fun i c hi => (⟨i + 1, Nat.succ_lt_succ hi⟩, value c m))).1

-- Changing representation commutes with the fold when the scores agree.
private theorem map_argMaxOn {α β : Type*} (f : α → β) (score : β → U)
    (h : α) (t : List α) :
    f (List.argMaxOn (score ∘ f) h t) = List.argMaxOn score (f h) (t.map f) := by
  rw [List.argMaxOn, List.argMaxOn, List.foldl_map]
  symm
  apply List.foldl_hom
  intro x y
  simp only [Function.comp_apply, apply_ite f]

-- Compare the executable list of scored indices to a fold over indices alone.
private theorem optPositionalStrategy_eq_argMaxOn (p : List ℕ) (m : N) (h : GameTree N U)
    (t : List (GameTree N U)) :
    optPositionalStrategy p m h t =
      List.argMaxOn (fun i => value ((h :: t).get i) m) 0
        ((List.finRange t.length).map Fin.succ) := by
  let child : Fin (t.length + 1) → GameTree N U := (h :: t).get
  let score (c : GameTree N U) := value c m
  let decorate (i : Fin (t.length + 1)) := (i, score (child i))
  let indices := (List.finRange t.length).map Fin.succ
  have hi : (t.mapFinIdx fun i c hi => (⟨i + 1, Nat.succ_lt_succ hi⟩, value c m)) =
      indices.map decorate := by
    apply List.ext_getElem <;> simp [indices, decorate, child, score]
  change (List.argMaxOn Prod.snd (decorate 0) _).1 = _
  rw [hi, ← map_argMaxOn]
  rfl

-- In a sorted list, each maximal candidate is at most the final winner.
private theorem le_argMaxOn_of_maximal {n : ℕ} (score : Fin n → U)
    (h : Fin n) (t : List (Fin n)) (j : Fin n)
    (hsorted : (h :: t).Pairwise (· ≤ ·)) (hj : j ∈ h :: t)
    (hmax : ∀ i, score i ≤ score j) :
    j ≤ List.argMaxOn score h t := by
  induction t generalizing h with
  | nil =>
    obtain rfl := List.mem_singleton.mp hj
    exact Fin.le_refl _
  | cons y ys ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · rcases List.mem_cons.mp (List.argMaxOn_mem score j (y :: ys)) with heq | hmem
      · rw [heq]
        exact Fin.le_refl _
      · exact (List.pairwise_cons.mp hsorted).1 _ hmem
    · simp only [List.argMaxOn, List.foldl_cons]
      split
      · exact ih y (List.pairwise_cons.mp hsorted).2 hj
      · rename_i hno
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hno (hmax h)).elim
        · exact ih h (hsorted.sublist (((List.Sublist.refl ys).cons y).cons_cons h))
            (List.mem_cons_of_mem _ hj)

/-- The chosen index is the greatest among all maximizing indices. -/
theorem optPositionalStrategy_isGreatest (p : List ℕ) (m : N) (h : GameTree N U)
    (t : List (GameTree N U)) :
    IsGreatest {j | ∀ i, value ((h :: t).get i) m ≤ value ((h :: t).get j) m}
      (optPositionalStrategy p m h t) := by
  rw [optPositionalStrategy_eq_argMaxOn]
  constructor
  · intro j
    apply List.argMaxOn_ge (fun i => value ((h :: t).get i) m)
    rw [← List.finRange_succ]
    exact List.mem_finRange _
  · intro j hj
    refine le_argMaxOn_of_maximal _ _ _ _ ?_ ?_ hj
    · rw [← List.finRange_succ]
      exact List.pairwise_le_finRange _
    · rw [← List.finRange_succ]
      exact List.mem_finRange _

/-- Positional backward induction selects the same child as `optStrategy`. -/
theorem optStrategy_realizedBy_optPositionalStrategy :
    (optStrategy : Strategy N U).RealizedBy optPositionalStrategy := by
  intro p m h t
  let child : Fin (t.length + 1) → GameTree N U := (h :: t).get
  let score (c : GameTree N U) := value c m
  have hc : ((List.finRange t.length).map Fin.succ).map child = t := by
    apply List.ext_getElem <;> simp [child]
  rw [optPositionalStrategy_eq_argMaxOn]
  change child (List.argMaxOn (score ∘ child) 0 _) = List.argMaxOn score h t
  rw [map_argMaxOn child score, hc]
  rfl

/-- From any position, the selected moves realize the backward-induction value. -/
theorem positionalOutcome_optPositionalStrategy_eq_value (p : List ℕ) (g : GameTree N U) :
    positionalOutcome optPositionalStrategy p g = value g :=
  (optStrategy_realizedBy_optPositionalStrategy.positionalOutcome_eq g p).trans
    (outcome_optStrategy_eq_value g)

/-- Positional backward induction is subgame-perfect on every finite tree. -/
theorem optPositionalStrategy_isStandardSubgamePerfect (g : GameTree N U) :
    IsStandardSubgamePerfect optPositionalStrategy g :=
  optStrategy_realizedBy_optPositionalStrategy.isSubgamePerfectOn_iff.mp
    (optStrategy_isSubgamePerfect.toSubgamePerfectOn g)

end GameTree
