/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ConditionalContinuation
public import EconCSLib.Math.Probability.FiniteLaw.Prune

/-!
# Conditional continuation on positive posterior occurrences

`FiniteConditionalContinuation.prunedLaw` drops zero-weight posterior
occurrences before running any continuations. It agrees with `law` on
impossible observations and on the ordered list of positive output atoms.
`prunedExpectRat` returns the same exact rational expectation as `expectRat`
without allocating a combined output law.

Both evaluators retain whole posterior values, so the same interface works
for complete histories, state prefixes and action-recording prefixes.
-/

@[expose] public section

namespace FiniteConditionalContinuation

variable {α β γ : Type*} [DecidableEq β]

/-- Condition on an observation and run `next` only at positive posterior
occurrences. A zero-mass observation returns `none`. -/
def prunedLaw (prior : FiniteLaw α) (observe : α → β) (observed : β)
    (next : α → FiniteLaw γ) : Option (FiniteLaw γ) :=
  (prior.conditionOnFiber observe observed).map fun posterior =>
    posterior.dropZeroWeights.bind next

/-- Impossible observations fail exactly as in the original evaluator. -/
@[simp]
theorem prunedLaw_eq_none_iff (prior : FiniteLaw α) (observe : α → β)
    (observed : β) (next : α → FiniteLaw γ) :
    prunedLaw prior observe observed next = none ↔
      prior.eventMass (fun sample => decide (observe sample = observed)) = 0 := by
  simp [prunedLaw]

/-- The pruned continuation has the same distribution as `law`. -/
theorem prunedLaw_equivalent (prior : FiniteLaw α) (observe : α → β)
    (observed : β) (next : α → FiniteLaw γ) :
    Option.Rel FiniteLaw.Equivalent
      (prunedLaw prior observe observed next) (law prior observe observed next) := by
  unfold prunedLaw law
  cases prior.conditionOnFiber observe observed with
  | none => exact .none
  | some posterior =>
      exact .some (posterior.dropZeroWeights_equivalent.bind
        fun sample => FiniteLaw.Equivalent.refl (next sample))

/-- The outputs even agree as sparse presentations after zero-weight
occurrences are discarded on both sides. -/
theorem prunedLaw_map_dropZeroWeights (prior : FiniteLaw α) (observe : α → β)
    (observed : β) (next : α → FiniteLaw γ) :
    (prunedLaw prior observe observed next).map FiniteLaw.dropZeroWeights =
      (law prior observe observed next).map FiniteLaw.dropZeroWeights := by
  simp [prunedLaw, law, Option.map_map, Function.comp_def]

/-- Evaluate each live continuation's payoff directly, without flattening
the continued laws into one list of final outcomes. -/
def prunedExpectRat (prior : FiniteLaw α) (observe : α → β) (observed : β)
    (next : α → FiniteLaw γ) (payoff : γ → ℚ) : Option ℚ :=
  (prior.conditionOnFiber observe observed).map fun posterior =>
    posterior.dropZeroWeights.expectRat fun sample => (next sample).expectRat payoff

/-- Pruning preserves the exact conditional expectation, including `none`
on zero-mass observations. -/
theorem prunedExpectRat_eq_expectRat (prior : FiniteLaw α) (observe : α → β)
    (observed : β) (next : α → FiniteLaw γ) (payoff : γ → ℚ) :
    prunedExpectRat prior observe observed next payoff =
      expectRat prior observe observed next payoff := by
  unfold prunedExpectRat expectRat law
  cases prior.conditionOnFiber observe observed with
  | none => rfl
  | some posterior =>
      simp only [Option.map_some, FiniteLaw.expectRat_bind]
      exact congrArg some
        (FiniteLaw.equivalent_iff_expectRat.mp posterior.dropZeroWeights_equivalent _)

end FiniteConditionalContinuation
