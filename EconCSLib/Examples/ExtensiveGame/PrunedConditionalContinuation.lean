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

end Examples.ExtensiveGame.PrunedConditionalContinuation
