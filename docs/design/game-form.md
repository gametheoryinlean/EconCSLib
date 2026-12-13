# Game forms and effective probability

A player chooses a Boolean. One implementation returns a single atom of
weight one at the chosen outcome. For a winning choice, a second implementation
returns two winning atoms of weight one half and a losing atom of weight zero.
The two lists have different lengths. Both give the same expected payoff
for every rational reward on outcomes. This example is checked in
[`GameFormClients.lean`](../../tests/GameFormClients.lean).

## Try a deviation before transferring equilibrium

The [offer tutorial](../../EconCSLib/Examples/GameForm.lean) starts with two
buttons. Accepting pays one and declining pays zero. A new menu adds a skip
button, which also pays zero. The inclusion of the old buttons misses skip.
For every possible switch on the new menu, we still have a switch on the old
menu with the same outcome.

| New button | Matching old button | Payoff |
|---|---|---|
| Accept | Accept | 1 |
| Decline | Decline | 0 |
| Skip | Decline | 0 |

In `Examples.DeviationCoverage`, read `not_surjective` and `covers` together.
The first proves the menu has a genuinely new strategy. The second supplies
the witnesses for `GameForm.Hom.OutcomeDeviationCompleteAt`. The proof of
`accept_isNash_extended` uses these witnesses and utility compatibility to
transfer the original player's Nash inequalities. If skipping instead led to
a new outcome paying two, the original optimum would fail on the new menu.

## Choosing a realization relation

| API | What must agree | When to use it |
|---|---|---|
| `GameForm` | Deterministic outcomes after applying the outcome map | Pure evaluation and strategy changes |
| `LawGameForm.RealizesVia` | The entire pushed-forward finite law, including its atom list | Exact execution and clients inspecting the representation |
| `LawGameForm.RealizesInDistribution` | All rational expectations after pushforward | Reordered atoms, repeated outcomes and insertions of zero mass |

Exact realization implies realization in distribution. Both relations compose.
The distributional comparison uses `FiniteLaw.Equivalent` and needs neither an
enumeration of outcomes nor a decision procedure for equality on outcomes.

For expected rational payoffs, `LawGameForm.IsNash.map_of_realizesInDistribution`
transfers a source equilibrium to a target profile. The hypotheses compare
the two profile laws and require every unilateral target deviation to have
a matching source deviation for that player. The proof compares the payoff of
each such pair. The source payoff uses the target reward after the outcome map.

The test also exhibits a source that always returns false. At the profile
choosing false, its law agrees with that of a player who can change the result
to true. If true pays one and false pays zero, only the first profile is an
equilibrium. This is why comparing the original profiles alone is insufficient.

## Continuations

`ContinuationGameForm` uses one complete strategy profile across all roots.
`IsNashOnRoots` checks the caller's declared set. Identifying this set with
all proper subgames needs a separate argument about the game representation.
`IndexedContinuationGameForm` adds a semantic index, for example a horizon.
The opt-in `EconCSLib.GameTheory.GameForm.LimitSPE` module gives a limit result
under pointwise convergence of each unilateral deviation at each declared
root. Choosing the current strategy as the deviation covers the original
payoff. The uniform error certificate is sufficient and covers even
undeclared roots. In the growing family in the tests, root `r > 0` has its
exact payoff once `n ≥ r`. At every horizon the winner still loses one unit
at root `n + 1`, which precludes uniform convergence.
The caller supplies the finite payoffs. In the positive example, the actual
Boolean outcome earns zero for false and `1 + 1/(n+1)` for true. The error
bound `1/(n+1)` works for both choices and tends to zero.
[`GameFormLimit.lean`](../../tests/GameFormLimit.lean) checks both positive cases
and reuses the [counterexample](../../EconCSLib/Examples/ExtensiveGame/InfiniteSPEBoundary.lean)
with a different, unrelated infinite payoff. Every finite horizon favors
false, while the infinite payoff favors true.

## Effective queries

The stable import includes `EconCSLib.Math.Probability.Effective`. A
`RatOracle` answers positive tolerance requests with rational intervals
of bounded width. An oracle alone need not enclose any one common value.
The separate enclosure and representation predicates express correctness. A concrete
backend computes the exact uniform probability of a finite union of closed
rational intervals in the unit interval. It clips bounds and uses
inclusion-exclusion. Repeated and overlapping intervals do not double-count
mass. The reference algorithm can take exponential time in the number of
intervals.

An `EffectiveKernel` must express each pulled-back indicator as a finite
rational combination of constants and coded source indicators. The uniform
kernel returns a constant for each event. A general measurable transition
probability need not have such a representation.

Use `EconCSLib.Math.Probability.Effective.Analytic` to connect these queries
to measures, kernels and integrals. In particular,
`EffectiveProbability.UniformUnitInterval.expectRat_eq_integral` proves the
rational result for a certified simple observable agrees with its volume
integral. A finite list of intervals describes an event of a continuous law.
It does not turn the uniform distribution into a finitely supported law.

`EconCSLib.Math.DependentFiber` supplies the independent equivalences needed
when the types of available actions vary with their indices. These helpers
import only Mathlib.

## Supported entry points

Import `EconCSLib.GameTheory.GameForm` for all stable game forms. The
deterministic core in `GameForm.Basic` works independently of strategic
games. Import `EconCSLib.GameTheory.GameForm.Strategic` or either aggregate
(`GameForm` or `EconCSLib`) for `GameForm.toStrategicGame` and
`GameForm.isNash_iff_toStrategicGame`. The strategic interpretation turns
outcome utilities into profile payoffs by composition.

[`GameFormAPI.lean`](../../tests/GameFormAPI.lean) checks the following
signatures through the root import. The law comparison and transfer tests
allow different source and target strategy and outcome universes.

| Area | Names |
|---|---|
| Deterministic | `GameForm.outcome`, `GameForm.IsNash`, `GameForm.toStrategicGame`, `GameForm.Hom.OutcomeDeviationCompleteAt` |
| Laws | `LawGameForm.RealizesVia`, `LawGameForm.RealizesInDistribution`, `LawGameForm.IsNash.map_of_realizesInDistribution` |
| Continuations | `ContinuationGameForm.IsNashOnRoots`, `IndexedContinuationGameForm.outcome` |
| Fibers | `Equiv.fiberEquivAt` |
| Effective probability in `EffectiveProbability` | `RatOracle.query`, `EffectiveLaw.expect`, `EffectiveLaw.bind`, `UniformUnitInterval.expectRat` |

[`EffectiveProbabilitySmoke.lean`](../../tests/EffectiveProbabilitySmoke.lean)
checks both endpoints of the oracle answers, including a kernel bind.
[`GameFormClients.lean`](../../tests/GameFormClients.lean) also exercises
signed observables and checks that the analytic leaves remain opt-in.
Before running [the declaration audit](../../tests/GameFormAudit.lean),
build `EconCSLib.Examples` and `EconCSLib.Math.Probability.Effective.Analytic`.
The examples include the limit counterexample. The audit checks both examples and
the library modules, including the strategic interpretation and analytic leaves.
