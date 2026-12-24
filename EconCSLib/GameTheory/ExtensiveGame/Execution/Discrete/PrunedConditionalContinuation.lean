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

Both evaluators retain whole posterior values. They are specialized below to
the policies of `ConditionalContinuation`: `prunedConditionalLawFrom` and
`prunedConditionalExpectedPayoffFrom` for complete Arena histories, and
`prunedConditionalPrefixLawFrom` for state and action-recording prefixes.
Prefer these when an excluded branch is expensive to continue.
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

namespace Arena.StochasticHistoryPolicy

variable {A : Arena} {start : A.State} {Observation : Type*}
variable [DecidableEq Observation]
variable [(state : A.State) → Decidable (A.IsTerminal state)]

/-- `conditionalLawFrom` without running the policy on histories of zero
posterior weight. -/
def prunedConditionalLawFrom (policy : A.StochasticHistoryPolicy start)
    (prior : FiniteLaw (A.HistoryFrom start))
    (observe : A.HistoryFrom start → Observation) (observed : Observation)
    (steps : ℕ) : Option (FiniteLaw (A.HistoryFrom start)) :=
  FiniteConditionalContinuation.prunedLaw prior observe observed fun history =>
    A.stochasticHistoryLawFrom policy history steps

/-- Pruning preserves the conditional history law. -/
theorem prunedConditionalLawFrom_equivalent
    (policy : A.StochasticHistoryPolicy start)
    (prior : FiniteLaw (A.HistoryFrom start))
    (observe : A.HistoryFrom start → Observation) (observed : Observation)
    (steps : ℕ) :
    Option.Rel FiniteLaw.Equivalent
      (policy.prunedConditionalLawFrom prior observe observed steps)
      (policy.conditionalLawFrom prior observe observed steps) :=
  FiniteConditionalContinuation.prunedLaw_equivalent _ _ _ _

/-- `conditionalExpectedPayoffFrom` without running the policy on histories
of zero posterior weight. -/
def prunedConditionalExpectedPayoffFrom
    (policy : A.StochasticHistoryPolicy start)
    (prior : FiniteLaw (A.HistoryFrom start))
    (observe : A.HistoryFrom start → Observation) (observed : Observation)
    (steps : ℕ) (payoff : A.HistoryFrom start → ℚ) : Option ℚ :=
  FiniteConditionalContinuation.prunedExpectRat prior observe observed
    (fun history => A.stochasticHistoryLawFrom policy history steps) payoff

/-- Pruning preserves the exact conditional payoff. -/
theorem prunedConditionalExpectedPayoffFrom_eq
    (policy : A.StochasticHistoryPolicy start)
    (prior : FiniteLaw (A.HistoryFrom start))
    (observe : A.HistoryFrom start → Observation) (observed : Observation)
    (steps : ℕ) (payoff : A.HistoryFrom start → ℚ) :
    policy.prunedConditionalExpectedPayoffFrom prior observe observed steps
        payoff =
      policy.conditionalExpectedPayoffFrom prior observe observed steps
        payoff :=
  FiniteConditionalContinuation.prunedExpectRat_eq_expectRat _ _ _ _ _

end Arena.StochasticHistoryPolicy

namespace KernelArena.StateHistoryPolicy

variable {A : KernelArena} {Observation : Type*} [DecidableEq Observation]
variable [(state : A.State) → Decidable (IsEmpty (A.Action state))]

/-- `conditionalPrefixLawFrom` without running the policy on state
prefixes of zero posterior weight. -/
def prunedConditionalPrefixLawFrom (policy : A.StateHistoryPolicy) (start : ℕ)
    (prior : FiniteLaw (A.StatePrefix start))
    (observe : A.StatePrefix start → Observation) (observed : Observation)
    (steps : ℕ) : Option (FiniteLaw (A.StatePrefix (start + steps))) :=
  FiniteConditionalContinuation.prunedLaw prior observe observed fun history =>
    policy.prefixLawFrom start history steps

/-- Pruning preserves the conditional state-prefix law. -/
theorem prunedConditionalPrefixLawFrom_equivalent (policy : A.StateHistoryPolicy)
    (start : ℕ) (prior : FiniteLaw (A.StatePrefix start))
    (observe : A.StatePrefix start → Observation) (observed : Observation)
    (steps : ℕ) :
    Option.Rel FiniteLaw.Equivalent
      (policy.prunedConditionalPrefixLawFrom start prior observe observed steps)
      (policy.conditionalPrefixLawFrom start prior observe observed steps) :=
  FiniteConditionalContinuation.prunedLaw_equivalent _ _ _ _

end KernelArena.StateHistoryPolicy

namespace KernelArena.EventHistoryPolicy

variable {A : KernelArena} {Observation : Type*} [DecidableEq Observation]
variable [(state : A.State) → Decidable (IsEmpty (A.Action state))]

/-- `conditionalPrefixLawFrom` without running the policy on event
prefixes of zero posterior weight. -/
def prunedConditionalPrefixLawFrom (policy : A.EventHistoryPolicy) (start : ℕ)
    (prior : FiniteLaw (A.EventPrefix start))
    (observe : A.EventPrefix start → Observation) (observed : Observation)
    (steps : ℕ) : Option (FiniteLaw (A.EventPrefix (start + steps))) :=
  FiniteConditionalContinuation.prunedLaw prior observe observed fun history =>
    policy.prefixLawFrom start history steps

/-- Pruning preserves the conditional event-prefix law. -/
theorem prunedConditionalPrefixLawFrom_equivalent (policy : A.EventHistoryPolicy)
    (start : ℕ) (prior : FiniteLaw (A.EventPrefix start))
    (observe : A.EventPrefix start → Observation) (observed : Observation)
    (steps : ℕ) :
    Option.Rel FiniteLaw.Equivalent
      (policy.prunedConditionalPrefixLawFrom start prior observe observed steps)
      (policy.conditionalPrefixLawFrom start prior observe observed steps) :=
  FiniteConditionalContinuation.prunedLaw_equivalent _ _ _ _

end KernelArena.EventHistoryPolicy
