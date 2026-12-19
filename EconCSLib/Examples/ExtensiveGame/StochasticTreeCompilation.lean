/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Interface.Compilation.Discrete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Stochastic-tree compilation regression

This example checks the public discrete-compilation facade, the exact
constructor chance law at the root, and the bounded endpoint/payoff-law
preservation theorems for `StochasticGameTree`.

The rational-payoff example checks the library's `depth` and
`expectedPayoffFrom` on an uneven tree with repeated occurrences. The
real-payoff example uses the library's fair coin. Its endpoint law reaches
leaves after one transition, while the bounded payoff evaluator needs a
second unit of fuel to read their payoffs.
-/

@[expose] public section

namespace Examples.ExtensiveGame.StochasticTreeCompilation

open StochasticGameTree

section TotalEvaluationRegression

/-- Nonuniform, nondegenerate rational weights for the three root occurrences. -/
def unevenLaw : FiniteLaw (Fin 3) where
  atoms := [(0, 1 / 2), (1, 1 / 3), (2, 1 / 6)]
  normalized := by norm_num

/-- The same decision subtree is visited at two different root paths. -/
def repeatedDecision : StochasticGameTree Unit ℚ :=
  .Player () 1 fun choice => .Leaf fun _ => if choice = 0 then 2 else -4

/-- Leaves occur at depths one, two, and three. The final two branches share
`repeatedDecision`, directly and through a one-child player node. -/
def unevenGame : StochasticGameTree Unit ℚ :=
  .Chance 2 (fun choice =>
    if choice.1 = 0 then .Leaf (fun _ => 5)
    else if choice.1 = 1 then repeatedDecision
    else .Player () 0 (fun _ => repeatedDecision)) unevenLaw

/-- Select the second child exactly at path `[2, 0]` when it is available;
select the first child elsewhere, including all one-child nodes. -/
def occurrencePolicy : Policy Unit ℚ :=
  fun path _mover arity _child =>
    if h : path = [2, 0] ∧ 0 < arity then ⟨1, by omega⟩
    else ⟨0, Nat.zero_lt_succ arity⟩

/-- The maximum is taken over all branches, not only the first child. -/
theorem unevenGame_depth : depth unevenGame = 4 := by decide

/-- A leaf is evaluated by the total evaluator immediately, but the existing
bounded interface still needs fuel one even for a nonzero leaf. -/
theorem leaf_fuel_boundary :
    expectedPayoffFrom headPolicy [] (.Leaf (fun _ : Unit => (7 : ℚ))) () = 7 ∧
    expectedPayoffWithFuel 0 headPolicy [] (.Leaf (fun _ : Unit => (7 : ℚ))) () = 0 ∧
    expectedPayoffWithFuel 1 headPolicy [] (.Leaf (fun _ : Unit => (7 : ℚ))) () = 7 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Equal subtree values retain distinct choices at their two occurrences. -/
theorem repeatedDecision_occurrence_payoffs :
    expectedPayoffFrom occurrencePolicy [1] repeatedDecision () = 2 ∧
    expectedPayoffFrom occurrencePolicy [2, 0] repeatedDecision () = -4 := by
  decide +kernel

/-- Exact weighted total evaluation preserves both the chance weights and
the different choices at the repeated subtree occurrences. -/
theorem unevenGame_total_payoff :
    expectedPayoffFrom occurrencePolicy [] unevenGame () = 5 / 2 := by
  decide +kernel

/-- An incoming path is retained rather than reset: prefixing `[7]` changes
the later occurrence choices and hence the total expectation. -/
theorem unevenGame_prefixed_payoff :
    expectedPayoffFrom occurrencePolicy [7] unevenGame () = 7 / 2 := by
  decide +kernel

/-- At fuel three the deepest negative payoff is still truncated to zero. -/
theorem unevenGame_insufficient_fuel :
    expectedPayoffWithFuel 3 occurrencePolicy [] unevenGame () = 19 / 6 := by
  decide +kernel

/-- The computed bound supplies the existing root interface's horizon. -/
theorem unevenGame_at_depth :
    expectedPayoffAtFuel (depth unevenGame) occurrencePolicy unevenGame () = 5 / 2 := by
  rw [expectedPayoffAtFuel_eq_expectedPayoff occurrencePolicy le_rfl]
  exact unevenGame_total_payoff

/-- Execute three compiled transitions. Retaining the occurrence path
`[2, 0]` gives the negative payoff on the last branch. Losing that path
would change the expectation to `7 / 2`. -/
theorem unevenGame_compiled_payoff :
    ((toExtensiveGame unevenGame).toArena.stochasticHistoryLawFrom
        (ExtensiveGame.ObservedChanceGame.BehavioralProfile.toHistoryPolicy
          (toObservedChanceGame unevenGame)
          (policyToBehavioralProfile unevenGame occurrencePolicy))
        ⟨unevenGame, Arena.History.nil⟩ 3).expectRat
          (fun history => (toExtensiveGame unevenGame).payoff history.1 ()) = 5 / 2 := by
  decide +kernel

end TotalEvaluationRegression

/-- Each occurrence has probability one half under `fairCoinLaw`. -/
theorem fairCoinLaw_apply (choice : Fin 2) :
    fairCoinLaw.mass choice = 1 / 2 := by
  fin_cases choice <;> decide +kernel

/-- The coin's two rational weights sum to one. -/
theorem fairCoinLaw_total :
    ∑ choice : Fin 2, fairCoinLaw.mass choice = 1 :=
  FiniteLaw.sum_mass fairCoinLaw

/-- The library's fair coin with real payoffs. -/
abbrev realCoin : StochasticGameTree (Fin 2) ℝ := fairCoinGame

/-- At fuel two the bounded evaluator gives player zero expected payoff one half. -/
theorem fairCoin_expected_player0_at_two :
    expectedPayoffAtFuel 2 headPolicy realCoin 0 = 1 / 2 := by
  rw [expectedPayoffAtFuel_eq_expectedPayoff headPolicy (g := realCoin) (fuel := 2) (by decide)]
  exact fairCoin_expected_player0_real

/-- Empty complete history of the fair-coin source tree. -/
def initialHistory :
    (toExtensiveGame realCoin).toArena.HistoryFrom realCoin :=
  Arena.HistoryFrom.nil
    (toExtensiveGame realCoin).toArena realCoin

/-- The fair-coin root is a genuine nonterminal chance state. -/
theorem initialHistory_isChance :
    (toExtensiveGame realCoin).isChanceState
      initialHistory.1 := by
  constructor
  · rfl
  · exact toExtensiveGame_not_isTerminal_chance realCoin 1
      (fun side => .Leaf fun i => if i = side then 1 else 0) fairCoinLaw

/-- The compiler does not reconstruct or renormalize the source coin law. -/
theorem compiledChanceKernel_eq_fairCoinLaw :
    (toObservedChanceGame realCoin).chanceKernel
        initialHistory initialHistory_isChance =
      fairCoinLaw := by
  rfl

/-- One bounded compiled step has exactly the recursively defined source
endpoint law after complete histories are forgotten. -/
theorem compiledEndpointLaw_one :
    ((toExtensiveGame realCoin).toArena.stochasticHistoryLawFrom
        (ExtensiveGame.ObservedChanceGame.BehavioralProfile.toHistoryPolicy
          (toObservedChanceGame realCoin)
          (policyToBehavioralProfile realCoin headPolicy))
        initialHistory 1).map Sigma.fst =
      endpointLawWithFuel 1 headPolicy [] realCoin := by
  exact stochasticHistoryLawFrom_map_endpoint
      realCoin headPolicy initialHistory 1

/-- The same execution also preserves the complete vector-valued payoff law. -/
theorem compiledPayoffLaw_one :
    ((toExtensiveGame realCoin).toArena.stochasticHistoryLawFrom
        (ExtensiveGame.ObservedChanceGame.BehavioralProfile.toHistoryPolicy
          (toObservedChanceGame realCoin)
          (policyToBehavioralProfile realCoin headPolicy))
        initialHistory 1).map
          (fun history =>
            (toExtensiveGame realCoin).payoff history.1) =
      (endpointLawWithFuel 1 headPolicy [] realCoin).map
        statePayoff := by
  exact stochasticHistoryLawFrom_map_payoff
      realCoin headPolicy initialHistory 1

end Examples.ExtensiveGame.StochasticTreeCompilation
