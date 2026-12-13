# Executable finite probability

`FiniteLaw` provides exact finite probability calculations for models that
supply nonnegative rational weights. Its algorithms and correctness theorems
live in `Math/Probability/`, with no game-theory dependency. The stable
`EconCSLib` import includes the aggregate
`EconCSLib.Math.Probability.FiniteLaw`.

## Start with two fair tosses

[Run the coin example](../../EconCSLib/Examples/FiniteLaw.lean) with
`lake build EconCSLib.Examples.FiniteLaw`. A ticket pays three units for
two heads. Learning that at least one toss landed heads changes its expected
payoff from three quarters to one. The final two checks distinguish a
worthless ticket from an impossible observation.

### Imports and client compatibility

For exact calculations use `import EconCSLib.Math.Probability.FiniteLaw`.
The same operations are available from `import EconCSLib`. The five
implementation modules below can evolve independently of that import path.
The [typed client](../../tests/FiniteLawAPI.lean) exercises this initial
compatibility set in the `FiniteLaw` namespace.

| Client task | Supported names |
|---|---|
| Construct, relabel and compose | `pure`, `map`, `bind`, `mass_bind` |
| Compare and evaluate | `Equivalent`, `mass`, `eventMass`, `expectRat` |
| Normalize and update | `normalize?`, `condition?`, `conditionOnFiber` |
| Combine laws | `independentPair`, `fintypePi`, `RelCoupling` |

Record clients also use `FiniteLaw.atoms`, `normalized` and the five
`RelCoupling` fields (`joint`, `leftEquivalent`, `rightEquivalent`,
`leftPositive`, `rightPositive`). Keep record construction and these
projections available. `Equivalent.hasPositiveAtom_iff` transports support
without requiring a caller to decide equality.

The test deliberately retains the existing explicit calling conventions.
In `@FiniteLaw.mass_bind` the target type precedes the source.
In `@FiniteLaw.conditionOnFiber` the signal sort precedes the sample type.
Ordinary calls infer both.
Theorems used in the game and measure clients below are checked at those
use sites. They have no separate guarantee for every explicit argument
order. The same applies to additional lemmas in the reading guide.

For integration use `import EconCSLib.Math.Probability.FiniteLaw.Measure`
and `open scoped FiniteLaw.MeasureNotation`. The
[Dirac example](../../EconCSLib/Examples/ExtensiveGame/FiniteLawIntegral.lean)
checks the resulting integral for a law with duplicate outcomes. To use both
the executable aggregate and the analytic bridge, import both explicitly.

When using Mathlib's conditional expectation, open `FiniteLaw.MeasureNotation`
inside a `section` limited to the Dirac calculations. Within that scope the
parser reads `μ[` as the start of a finite sum, so write `(μ)[f | m]` or
`MeasureTheory.condExp m μ f` for conditional expectation. After `end` the
usual `μ[f | m]` works again.

## §1. Representation and reading order

A `FiniteLaw α` contains a `List (α × ℚ≥0)` and a proof that the weights sum
to one. Repeated outcomes and zero-weight entries are allowed. The carrier
`α` need not be finite or decidably equal: the list supplies the finite data
needed to execute `map`, `bind`, and rational expectation.

Read the implementation in this order.

| Module | Purpose and main entry points |
|--------|-------------------------------|
| `FiniteLaw/Core.lean` | Point laws, composition, mass, expectation, semantic equivalence, normalization |
| `FiniteLaw/Product.lean` | `independentPair`, `finPi`, `fintypePi`, product mass and marginal theorems |
| `FiniteLaw/Conditioning.lean` | `condition?`, `conditionOnFiber`, posterior mass and independent-table conditioning |
| `FiniteLaw/Coupling.lean` | `RelCoupling`, its marginal witnesses, mapping and composition |
| `FiniteLaw/DeferredSampling.lean` | `FreshQueryTree`, execution with a table or on demand, deferred-decisions theorem |
| `FiniteLaw/Measure.lean` (opt-in) | Finite Dirac interpretation: measurable event mass, pushforward, bind, and integration |

These modules extract the finite-probability foundation developed for the
EFG work. They do not depend on its strategy, history, or compiler APIs.

## §2. Minimal assumptions and equality

| Operation | Additional data or assumptions | Meaning |
|-----------|--------------------------------|---------|
| `pure`, `map`, `bind` | None on the outcome carrier | Construct and compose normalized finite laws |
| `eventMass`, `condition?` | An executable predicate `α → Bool` | Sum or condition on selected occurrences |
| `expectRat` | A supplied payoff `α → ℚ` | Compute an exact rational expectation |
| `mass` | `[DecidableEq α]` | Add all occurrences equal to an outcome |
| `conditionOnFiber` | `[DecidableEq β]`, an observation `α → β` | Condition on an observed value without equality on `α` |
| `finPi` | A family indexed by `Fin k` | Sample independent coordinates |
| `fintypePi` | `[Fintype I] [LinearOrder I]` | Enumerate and sample a general finite index type |

Equality of structures compares atom lists. `FiniteLaw.Equivalent` instead
compares expectations of every rational-valued function. It expresses the
semantic equality needed for composition, reindexing, and deferred sampling
without requiring decidable equality on the carrier. With decidable equality,
`Equivalent.of_mass_eq` derives it from equality of point masses.

The explicit order for `fintypePi` gives an executable enumeration. Its
reindexing and marginal theorems describe the resulting law using
`Equivalent`. The atom-list order may differ.

For a finite payoff table, `sum_mass` supplies normalization and
`expectRat_eq_sum_mass` groups all copies of each outcome. On an infinite
carrier use `expectRat_eq_sum_mass_of_mem` with a finite cover of the stored
outcomes. No order on the outcomes is needed. For a family of independent
laws `p i` on finite, decidably equal types `X i`, `expectRat_fintypePi`
specializes the evaluation to

$$
  \mathbb E[v(X)] =
  \sum_{x \in \prod_i X_i} \left(\prod_i p_i(x_i)\right) v(x).
$$

Here each coordinate can have its own type. The theorem compares the
executable law to the usual finite sum. Constructing the law alone requires
no enumeration of the coordinate types. For correlated plans, supply a joint law
to retain the dependence between coordinates.

## §3. Partial conditioning and fresh queries

`normalize?` returns `none` for an empty or zero-total-weight list. A
successful normalization divides the listed weights by their sum.
`condition?` and `conditionOnFiber` consequently return `none` on a zero-mass
event or fiber. A successful posterior whose expected payoff is zero remains
`some 0` after mapping expectation over the result. Callers must handle an
absent posterior explicitly.

Use `fiberPossible_iff_hasPositiveAtom` to turn support of the observation
law into the premise for conditioning. The expectation formulas
`expectRat_condition?` and `expectRat_conditionOnFiber` apply to any signed
rational payoff when the posterior exists. `Equivalent.conditionOnFiber`
preserves absence as well as semantic equivalence of successful posteriors.

Both constructions below test equality only on the observed signals.

- `bind_conditionOnFiber` proves that sampling a signal, drawing a compatible
  hidden sample from its posterior, and continuing with both yields the same
  law as continuing directly. Any supplied fallback on impossible signals
  contributes zero. This does not prescribe off-path behavior in a game.
- `fintypePi_conditionOnFiber` conditions an independent table on a signal
  computed from one coordinate. The other coordinates keep their laws. The
  coordinate can itself be a plan on infinitely many histories. For direct
  observation of its value, `fintypePi_conditionOnFiber_apply` retains the
  original calling convention.

`RelCoupling R left right` carries a finite joint law of related pairs and
proofs that its projections are equivalent to the supplied marginals.
Mapping and binding construct new joint laws from those witnesses.

`FreshQueryTree X R remaining` records the coordinates still available to
query. A query removes its coordinate from that set, so a path cannot query
the same coordinate twice. Chance nodes allow additional supplied finite
randomness. `runPresampled_eq_runOnDemand` proves that sampling the available
table in advance and sampling coordinates when queried produce equivalent
output laws. The caller supplies the tree with its freshness evidence; this
module does not construct that evidence for an arbitrary game or program.

## §4. Execution and analytic boundary

The executable aggregate imports `Core`, `Product`, `Conditioning`,
`Coupling`, and `DeferredSampling`. All executable operations consume finite
lists; neither global classical equality nor a measure-producing definition
is needed. Proof helpers and representation details remain private where no
external consumer needs them.

The opt-in `FiniteLaw.Measure` module proves that the weighted Dirac sum
agrees with exact event mass and expectation. It also proves normalization,
pushforward, measurable bind, and invariance under semantic equivalence.
The analytic theorems state the required measurability assumptions explicitly;
they do not impose a measurable-space instance on the executable carrier.
`measure_eq_of_equivalent` works on every measurable space. The converse in
`equivalent_iff_measure_eq` uses measurable singletons. For instance, with
the trivial σ-algebra on `Bool`, the two point laws induce the same measure
but the identity event separates their exact masses.

## §5. Examples, verification, and scope

[`tests/FiniteLawSmoke.lean`](../../tests/FiniteLawSmoke.lean) exercises exact
coin probabilities, repeated atoms, a function-valued infinite carrier,
zero-mass conditioning, finite products, couplings, and a fresh-query tree.
It evaluates the library algorithms with `#guard` and instantiates their
correctness theorems with ordinary Lean proofs.

[`tests/FiniteLawAudit.lean`](../../tests/FiniteLawAudit.lean) discovers
declarations by their owning module, including private and generated ones
and the opt-in measure bridge.
It rejects noncomputable declarations and axiom dependencies beyond
`propext`, `Quot.sound`, and `Classical.choice`. Unsafe or partial
declarations are accepted only for Lean-generated recursion and constructor-
index implementation helpers with a safe total definition in the same module.
An opaque wrapper from `partial def` is rejected. The audit replays safe
declarations into an environment containing only external imports. It
reports generated helpers and declarations already present in that
environment separately. Each implementation module must contribute declarations.
The audit checks that every safe declaration submitted for replay is present
in the resulting kernel environment. A name collision requires identical safe
`ConstantInfo`. The standard logical-axiom allowance does not permit
noncomputable runtime definitions.

[`tests/FiniteLawMeasureSmoke.lean`](../../tests/FiniteLawMeasureSmoke.lean)
exercises the measure interpretation of duplicate and zero-weight atoms
and its exact integral correspondence with a point law. It also checks the
two-point counterexample above.

[`tests/FiniteLawClients.lean`](../../tests/FiniteLawClients.lean) imports
the stable root and checks that `FiniteLaw.Measure` is absent. It proves the
independent expected payoff formula against `StrategicGame.expectedPayoff`
for payoffs in a linearly ordered field, including arbitrary real payoffs.
The weights still come from finite rational laws. For rational payoffs it
also verifies the executable `expectRat` directly. The same test retains
source-indexed actions under `ExtensiveGame.next` and conditions function-valued
plans without assuming decidable equality on functions.

Run the following checks from the repository root.

```bash
lake build
lake build EconCSLib.Examples
lake env lean -DwarningAsError=true tests/FiniteLawAPI.lean
lake env lean -DwarningAsError=true tests/FiniteLawClients.lean
lake env lean -DwarningAsError=true tests/FiniteLawSmoke.lean
lake env lean -DwarningAsError=true tests/FiniteLawAudit.lean
lake env lean -DwarningAsError=true tests/FiniteLawMeasureSmoke.lean
python3 scripts/check_lean_placeholders.py EconCSLib EconCSLib.lean tests/FiniteLaw*.lean
git diff --check
```

The executable scope is supplied finite rational data. This interface does
not construct arbitrary real-weighted laws, general measure-theoretic
kernels, or infinite path measures. Its lists also make no efficiency claim:
independent products can enumerate exponentially many combinations.
