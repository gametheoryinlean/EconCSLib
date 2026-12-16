# Exact finite absorbing Markov chains

`FiniteMarkovChain.Chain n m` models a fixed finite Markov chain with rational
transition probabilities, `n` nonterminal states, `m` absorbing terminal states,
and a rational terminal reward. This extracts the finite-chain algorithms
developed alongside the EFG work into a mathematics layer that depends only
on `FiniteLaw` and Mathlib.

A fair coin decides whether to stop. Stopping pays six. The expected
reward is six and the expected duration is two transitions. The functions
`Chain.expectedReward` and `Chain.expectedDuration` read those quantities
from one successful result, in that order.

## Representation and reading order

| Module | Purpose |
|--------|---------|
| `Math/Probability/FiniteMarkovChain.lean` | Transition rows, censored finite execution, absorption checks, exact Bellman solving |
| `Math/Probability/FiniteMarkovChain/Semantics.lean` | Summability, the first-hit probability law, integrability, and correctness of the actual solver output |
| `Examples/FiniteMarkovChain.lean` | Geometric waiting, multiple terminal outcomes, a cyclic chain, domain rejection, and ordinary theorem consumers |

The stable `EconCSLib` aggregate imports the executable module. Import
`EconCSLib.Math.Probability.FiniteMarkovChain.Semantics` explicitly for its
analytic correctness theorems. The executable entry point does not import
this analytic leaf or the examples.

The nonterminal and terminal blocks have type `Matrix (Fin n) (Fin n) ℚ≥0`
and `Matrix (Fin n) (Fin m) ℚ≥0`. Each complete nonterminal row sums to one.
The `Fin` encodings supply executable enumeration and equality. Absorption
is checked later, so the structure also represents chains in which some
nonterminal states form a closed communicating class; those states are
recurrent, not transient. When `autoCheck` succeeds, survival tends to zero
from every nonterminal state, so informally every nonterminal state is
transient.
No inverse, candidate solution, or moment bound is stored in the model.

This is a fixed Markov specification. Applying it to an EFG requires a
separate justification that the chosen states retain the relevant history
and that transitions implement the intended policy.

## Execution and time

`C.run horizon i` returns a normalized `FiniteLaw` of censored outcomes:

- `Sum.inl j`: execution is still nonterminal at the supplied horizon;
- `Sum.inr (r, a)`: the first terminal outcome is `a`, after **`r + 1`** transitions.

The `r` coordinate counts preceding nonterminal transitions. Distinct first-hit
times remain distinct outcomes. `run_expect` specifies the complete finite
law through nonterminal matrix powers and first-hit coefficients;
`run_firstHit` identifies individual hit coefficients and `run_survival`
identifies unfinished mass. A finite horizon preserves unfinished mass even
for an almost-surely absorbing chain.

`C.resume elapsed more` continues only the outcomes that are still active.
For every start, `C.run_add` gives the exact equality

```lean
C.run (elapsed + more) i = (C.run elapsed i).bind (C.resume elapsed more)
```

The two expressions even agree on atom order. An existing hit keeps its
time, and a new hit records the elapsed steps. This works on closed classes
as well as absorbing chains.

For example, a fair repeat-or-stop chain with terminal reward six has
unfinished mass `1/4` after two steps. Its two observed hit outcomes have
masses `1/2` and `1/4`, while `autoSolve` returns expected reward six and
expected duration two.

## Checking and solving

| API | Contract |
|-----|----------|
| `admissible k c` | Checks `0 < k`, `0 ≤ c < 1`, and a common `k`-step survival bound `c` on every nonterminal row |
| `solveLinear A b` | Checks the rational determinant and computes Cramer's solution, or returns `none` for a singular matrix |
| `solve k c` | Checks the supplied bound and solves the reward and duration Bellman systems |
| `autoBound`, `autoCheck` | Compute the largest `(n + 1)`-step survival probability and check full-domain absorption |
| `autoSolve` | Compute the bound and return exact reward and duration functions, including the terminal values |

Both solvers return an `Except` containing the same ordered pair of
functions on nonterminal and terminal states. For the two-stage model,
the first transition is mandatory. The subsequent geometric wait takes
two transitions on average and pays either −2 or 6 with equal probability.

```lean
import EconCSLib.Examples.FiniteMarkovChain

open FiniteMarkovChain Examples.FiniteMarkovChain

#guard twoStage.autoSolve.map (fun s =>
  (Chain.expectedReward s (.inl 0), Chain.expectedDuration s (.inl 0))) = .ok (2, 3)
```

The same expression works with `(twoStage.solve 2 (1/2))`.
`solve_eq_autoSolve_of_admissible` proves that every accepted bound gives
the same result as `autoSolve`, including both functions on all states.
The bound controls admission to the solver. For example, a one-step bound
of `1/2` fails here because the first step always leaves state zero's run
unfinished. Mapping over `Except` propagates that error.

`finite_horizon_complete` proves that any positive-probability terminal route
has a witness within `n` steps. `autoCheck_iff_reaches` consequently identifies
the automatic test with existence of such a route from every supplied
nonterminal state. The additional step keeps the automatic block length
positive when `n = 0`; the maximum over an empty nonterminal domain is zero.

Automatic rejection returns `SolveError.absorptionBound`. It concerns the entire
supplied nonterminal domain: one start may terminate even when another is a
closed class. `autoCheck_failure` supplies a state whose survival probability
is one at every horizon. No successful start is silently selected or closed
class silently removed.

The low-level solver also exposes `SolveError.singular`. In the executable
module, `det_ne_zero` proves that a valid absorption bound makes `1 - Q`
nonsingular: a vector fixed by `Q` is also fixed by `Q ^ k`, and at a
coordinate of maximal absolute value the `k`-step rows shrink it by `c < 1`.
Hence `solve_ne_singular` and `autoSolve_ne_singular` rule out this error
for both entry points, even when a supplied bound fails, and
`exists_autoSolve_eq_ok_iff` states that automatic solving succeeds exactly when
`autoCheck` does. None of this needs the analytic leaf.
For a successful result, `solve_terminal` gives the terminal reward and
zero duration at every terminal start. This fact is available from the
executable import alone, including for negative rewards.

## Correctness and source organization

Read the semantic proof in four stages: summable matrix powers, the normalized
first-hit law `C.firstHitMeasure i`, reward and time integrability, then
`solve_correct`.
`autoCheck_iff_absorbsAll` proves that the exact finite check is equivalent to
survival tending to zero for every supplied start. `autoSolve_correct` proves
success, both Bellman equations, uniqueness, normalization, integrability,
and equality between the actual rational output and the two real integrals.
`solve_integrals` identifies the two named readings with those integrals
given just the successful observation. The same theorem works directly on
an automatic result, as shown in [`delayed_autoExpectations`](../../EconCSLib/Examples/ExtensiveGame/FiniteMarkovChainSemantics.lean),
where Lean infers `k = n + 1` and `c = C.autoBound`. `autoSolve_integrals`
states the same for an automatic result read with the plain pair
projections. Neither needs a separate proof of the check.
`firstHitMeasure_singleton_eq_run` identifies the mass of each pair `(r, a)` under
the first-hit law with the probability that `run` returns that first hit,
for every horizon greater than `r`.

The executable module exposes the one-step kernel `step` (with `run_succ`
unfolding `run` through it), row expectations, row normalization,
nonnegativity and survival bounds for reuse in other finite-chain arguments.
The absorption hypothesis stays local to the semantic results that use it.

Analytic sums and integrals occur in propositions and proofs. They do not
provide an algorithm for arbitrary real-weighted chains, infinite-state
kernels, or general infinite path measures. The solver uses dense rational
determinants and Cramer's rule, so its cost grows factorially with the number
of nonterminal states. In an informal `#eval!` timing on a path chain, `solve`
took about one second at seven states and over a minute at nine. It is meant
for small exact models. Larger concrete results should be proved with
`solve_eq_ok_of_bellman`, which checks the linear equations instead.

## Verification

The [finite regressions](../../EconCSLib/Examples/ExtensiveGame/FiniteMarkovChain.lean)
also exercise the plain pair projections. Their
[semantic counterparts](../../EconCSLib/Examples/ExtensiveGame/FiniteMarkovChainSemantics.lean)
consume the first-hit integral theorems. Both are opt-in examples.

`tests/FiniteMarkovChainSmoke.lean` evaluates the formal library through the
worked models with `#guard`, including multi-step and cyclic absorption,
negative terminal rewards, singular systems, invalid bounds, domain-wide
rejection, split horizons, and empty nonterminal or terminal domains. The
`branching` model has different expected rewards at its two starts.
[`Examples/FiniteMarkovChain.lean`](../../EconCSLib/Examples/FiniteMarkovChain.lean)
proves the concrete geometric integrals and the `branching` solution with
ordinary Lean proofs; the latter checks the Bellman equations and applies
`autoSolve_eq_ok_of_bellman`, so no determinant is unfolded.

`tests/FiniteMarkovChainClients.lean` checks the root import boundary,
two consecutive resumptions, and an arbitrary rational payoff observable.
It compares two valid bounds for any chain and checks terminal readings
from a successful automatic result. A separate one-step exit returns
reward −4 and duration 1.

`tests/FiniteMarkovChainAudit.lean` checks that the executable import excludes
the semantic leaf, examples and `Mathlib.MeasureTheory` modules. It inspects
declarations owned by both library modules and all three example files,
including private and generated ones. Noncomputable declarations are checked
separately, for the whole library, by `scripts/check_noncomputable.py`: the
executable module is listed in `scripts/noncomputable_allowlist.json` and must
contain none, and the analytic leaf has one reviewed entry, the measure
`firstHitMeasure`, which is built from the computable coefficients `C.hit` and
tied to `run` by `firstHitMeasure_singleton_eq_run`. The audit also rejects nonstandard axiom
dependencies, then replays safe declarations in a fresh environment containing only external
imports. Recursion helpers and constructor-index implementations must have a safe
total definition in the same owner module. The audit checks Lean's compiler
mapping for constructor indices and counts the generated helpers separately.

```bash
lake build
lake build EconCSLib.Examples
lake build EconCSLib.Math.Probability.FiniteMarkovChain.Semantics
lake env lean -DwarningAsError=true tests/FiniteMarkovChainSmoke.lean
lake env lean -DwarningAsError=true tests/FiniteMarkovChainAudit.lean
lake env lean -DwarningAsError=true tests/FiniteMarkovChainClients.lean
python3 scripts/check_lean_placeholders.py EconCSLib EconCSLib.lean tests/FiniteMarkovChain*.lean
git diff --check
```

## References

- J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960,
  Chapter III.
- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd ed.,
  American Mathematical Society, 1997, Section 11.2.
