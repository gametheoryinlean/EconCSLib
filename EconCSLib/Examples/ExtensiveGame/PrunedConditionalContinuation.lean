/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.PrunedConditionalContinuation
import Mathlib.Tactic.NormNum

/-!
# Pruning an excluded continuation

The observation excludes state one, which carries half the prior mass.
The other half consists of three occurrences, two at the same state.
The pruned continuation keeps each surviving occurrence and skips the
entire excluded continuation, whatever its output law.

The second part runs a history policy for 30 steps after excluding a branch
that doubles at every step. Without pruning, evaluation would generate more
than a billion zero-weight histories.
-/

@[expose] public section

namespace Examples.ExtensiveGame.PrunedConditionalContinuation

open FiniteConditionalContinuation

/-- State one is excluded by the observation. State two occurs twice. -/
def prior : FiniteLaw ℕ where
  atoms := [(0, 1 / 6), (1, 1 / 2), (2, 1 / 6), (2, 1 / 6)]
  normalized := by norm_num

/-- The signal tells us whether the state differs from one. -/
def observe (state : ℕ) : Bool := state != 1

/-- The original posterior records the excluded occurrence with zero weight. -/
theorem posterior_atoms :
    (prior.conditionOnFiber observe true).map FiniteLaw.atoms =
      some [(0, 1 / 3), (1, 0), (2, 1 / 3), (2, 1 / 3)] := by
  decide +kernel

/-- An arbitrary continuation on the excluded branch. -/
def next (excluded : FiniteLaw ℕ) (state : ℕ) : FiniteLaw ℕ :=
  if state = 1 then excluded else FiniteLaw.pure (3 * state + 1)

/-- Computing the atoms needs no information about the excluded law. -/
theorem pruned_atoms (excluded : FiniteLaw ℕ) :
    (prunedLaw prior observe true (next excluded)).map FiniteLaw.atoms =
      some [(1, 1 / 3), (7, 1 / 3), (7, 1 / 3)] := by
  have h := posterior_atoms
  unfold prunedLaw
  cases hp : prior.conditionOnFiber observe true with
  | none => simp [hp] at h
  | some posterior =>
      simp [hp] at h
      simp only [Option.map_some, FiniteLaw.bind_atoms, FiniteLaw.dropZeroWeights, h]
      norm_num [next]

/-- The three live payoffs average to five. -/
theorem pruned_expectation :
    prunedExpectRat prior observe true (next prior) (fun n => n) = some 5 := by
  decide +kernel

/-- The unpruned evaluator returns the same exact rational payoff. -/
theorem original_expectation :
    expectRat prior observe true (next prior) (fun n => n) = some 5 := by
  rw [← prunedExpectRat_eq_expectRat]
  exact pruned_expectation

/-- Observing a state outside the prior gives no conditional payoff. -/
theorem impossible_observation :
    prunedExpectRat prior id 3 (next prior) (fun n => n) = none := by
  decide +kernel

/-- The root leads to a terminal state or to one with two looping actions. -/
inductive Node
  | root
  | quiet
  | busy
  deriving DecidableEq

/-- A fair choice between stopping and an endlessly branching state. -/
abbrev arena : Arena where
  State := Node
  Action
    | .root => Bool
    | .quiet => Empty
    | .busy => Bool
  next
    | .root, stop => if stop then .quiet else .busy
    | .busy, _ => .busy

instance (s : arena.State) : Decidable (arena.IsTerminal s) := by
  cases s
  · exact isFalse fun h => h.false true
  · exact isTrue ⟨Empty.elim⟩
  · exact isFalse fun h => h.false true

/-- A fair coin over two actions. -/
def coin : FiniteLaw Bool where
  atoms := [(true, 1 / 2), (false, 1 / 2)]
  normalized := by decide +kernel

/-- Toss the coin at every live history. -/
def policy : arena.StochasticHistoryPolicy Node.root := fun history live =>
  match h : history.1 with
  | .root => coin
  | .quiet => (live (by rw [h]; exact ⟨Empty.elim⟩)).elim
  | .busy => coin

/-- The law after the first choice. -/
def firstStep : FiniteLaw (arena.HistoryFrom Node.root) :=
  arena.stochasticHistoryLawFrom policy ⟨_, Arena.History.nil⟩ 1

/-- Learning that play stopped excludes the branching state, which is then
never continued. -/
theorem pruned_policy_payoff :
    policy.prunedConditionalExpectedPayoffFrom firstStep
      (fun history => decide (history.1 = Node.quiet)) true 30
      (fun history => if history.1 = Node.quiet then 7 else 0) = some 7 := by
  decide +kernel

end Examples.ExtensiveGame.PrunedConditionalContinuation
