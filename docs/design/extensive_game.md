# Extensive games — API design

Developer-facing design notes for the two extensive-game representations in
`EconCSLib/GameTheory/ExtensiveGame/`: the general state-space `Arena` model
and the finite perfect-information, no-chance inductive `GameTree` model.

Start with the [worked example and import guide](efg-entry-points.md) or
the [module directory](efg-module-status.md). See the [migration guide](efg-api-migration.md) for execution,
representation maps and changed tree interfaces.

Part of the [design documentation set](README.md). Complements, does not replace:

- [`docs/design.md`](../design.md) — project-wide architecture and rules.
- `docs/knowledge/` — the published mathematical blueprint (textbook layer).

## Arena structural core

The state-space model separates universal extensive-game structure from
assumptions needed only by particular semantics or algorithms:

```text
Arena
  → ControlledGame
  → histories and complete plays
  → ControlledObservedGame
```

- `Arena` stores only states, dependent legal actions, and transitions.
- `ControlledGame` adds an initial state and a mover label. A nonterminal state
  with `mover = none` is non-player-controlled (and may later be interpreted
  as nature); `isNonPlayerState` is the canonical predicate for this case.
  The compatibility name `isChanceState` supplies no probability law by
  itself.
- A mover label on a terminal state is ignored. In particular, observed games
  create decision-information coordinates only from nonterminal histories.
- `Arena.History` records action occurrences, so two paths that reach the same
  state remain distinct.
- `Arena.CompletePlayFromHistory` represents both infinite play and finite play
  by stuttering after a terminal history.
- `ControlledObservedGame` adds public/private observations, decision
  information, information-indexed actions, and pure strategies indexed by represented
  decision information. Raw profiles may also cover unused labels.
  `AllDecisionInfoRepresented` is the optional no-junk certificate asserting
  that every declared strategy coordinate comes from a concrete nonterminal
  player decision; the carrier does not bake this modelling assumption into
  its data.

Its universe mapping is
`base : ControlledGame.{uN, uA, uS} N`: both the concrete action fiber and
`InfoAction` live in `uA`, while the state carrier remains independently in
`uS`. This order follows the public player/action/state universe order of
`ControlledGame`; reversing `uA` and `uS` would accidentally align abstract
information actions with the state universe.

Endpoint reachability and occurrence-sensitive history are connected by
`Arena.reachable_iff_nonempty_history`. The proposition records that at least
one history exists without identifying distinct action histories that merge
at the same state.

The opt-in import
`EconCSLib.GameTheory.ExtensiveGame.Interface.StructuralCore` exposes exactly
these structural facilities. It does not require finiteness, decidable
equality, termination, an objective, a payoff interpretation, a probability
law, perfect recall, or an equilibrium concept. Those assumptions belong in
separate higher layers.

The import boundary is physical rather than documentary:

```text
Structural/Basic.lean
  → Structural/Reachability.lean
  → Structural/History.lean
      ├→ Execution/CompletePlay.lean
      └→ Observed/Controlled.lean
            → Observed/Controlled/Infrastructure/WellFormed.lean
  → Interface/StructuralCore.lean  (facade over both branches)
```

The compatibility modules `Basic.lean`, `Execution/Reachability.lean`, and
`Execution/History.lean` add the historical payoff-aware `ExtensiveGame`
carrier and its projections, but are not imported by the structural facade.
The import-boundary regression checks that `ExtensiveGame` and
`ExtensiveGame.payoff` remain unavailable through the narrow facade.

The compatibility migration is closed by explicit definitional bridges:

- `ExtensiveGame.ofControlledGame_toControlledGame_self` is the
  forget-payoff/reattach-payoff round-trip;
- `ExtensiveGame.isReachable_iff_toControlledGame` identifies historical root
  reachability with the canonical controlled predicate;
- `ExtensiveGame.unfold_toControlledGame` and `unfold_toArena` show that the
  historical payoff-aware unfolding delegates to the canonical controlled
  and Arena unfoldings.

`Examples.ExtensiveGame.LegacyApiMigration` compiles these bridges through the
historical import path. The root exports `Interface.Execution.Finite`.
Use an explicit import of `BehaviorStrategy` for real simplex profiles.

`ExtensiveGame N U` remains as the state-payoff compatibility layer over
`ControlledGame N`. Its state payoff is convenient for the existing API but
is not the authoritative semantics for general terminal-history or infinite
play objectives.

This parent-structure migration is intentionally **not source-compatible at
the generated-constructor boundary**. Field projections and most named
structure literals remain compatible, but positional calls to
`ExtensiveGame.mk` and pattern matches on the old generated constructor must
be migrated. Downstream code should construct games with
`ExtensiveGame.ofArena arena init mover payoff`, or wrap existing controlled
dynamics with `ExtensiveGame.ofControlledGame base payoff`; neither API exposes
the parent-record layout.

`Arena.unfoldEndpoint` is the canonical projection from an unfolded history
state back to its compact Arena endpoint. Its transition theorem records that
this projection commutes with `next`; later simulation or compiler layers can
build on that theorem without entering the minimal carrier.

## Order assumptions

The tree itself stores no order or finiteness instances. Outcomes follow
a supplied policy. Comparing outcomes uses a total preorder. Constructing
the backward-induction policy and computing its value further require
`[DecidableLE U]`. Rational addition and negation enter the zero-sum layer.

## Module map

```
GameTheory/ExtensiveGame/
  GameTree.lean              -- the inductive type, size, children, Subtree, strong_induction  (§1)
  BackwardInduction.lean     -- value / valueList (argmax), value_Node_ge                       (§2)
  GameTreeSPE.lean           -- Strategy, outcome, optStrategy, IVariant, SPE, Kuhn_exists_SPE   (§3,§4)
  GameTreeNE.lean            -- IsNashEquilibrium, IsSubgamePerfectOn, Kuhn_exists_NE     (§4)
  GameTreePositional.lean    -- position-indexed strategies, standard SPE and NE bridges     (§4)
  GameTreeStrategicForm.lean -- toStrategicGame bridge to the normal-form module                 (§4)
  Zermelo.lean               -- IsZeroSum, value₀, zermelo_determinacy (saddle value)            (§5)
```

Conventions: `[MSZ, Ch. 3]` = Maschler/Solan/Zamir, *Game Theory* (Cambridge,
2013), extensive games. "Minimal assumptions" lists what a declaration needs on
top of the always-present `{N U : Type*}`. Signatures abbreviated; source is
authoritative.

---

## 1. Core model — the `GameTree` type

File: [`GameTree.lean`](../../EconCSLib/GameTheory/ExtensiveGame/GameTree.lean)

```lean
inductive GameTree (N : Type*) (U : Type*) : Type _
  | Leaf (payoff : N → U)
  | Node (mover : N) (head : GameTree N U) (tail : List (GameTree N U))
```

| name | Minimal assumptions | Meaning |
|------|--------------------|---------|
| `GameTree N U` | **none** | Finite perfect-info game: players `N`, payoffs `U`. |
| `Leaf payoff` | none | Terminal node with payoff vector `N → U`. |
| `Node mover head tail` | none | Decision node owned by `mover`, children `head :: tail`. |

Two modelling choices are load-bearing:

- **Finiteness is the inductive type itself** — no separate well-foundedness
  hypothesis is ever needed.
- **Children are non-empty by construction.** A `Node` carries `head` *plus*
  `tail : List`, so `children = head :: tail` is always non-empty
  (`children_node_ne_nil`). This is why backward induction can always pick a
  child — there is no empty-node edge case.
- **No `Nature` constructor.** The core stays chance-free. Separate stochastic
  tree modules model chance where the additional utility infrastructure is
  appropriate. `StochasticGameTree.ofGameTree` embeds a `GameTree`, and
  `StochasticGameTree.expectedPayoff_ofGameTree` identifies the untruncated
  expected payoff of the embedding with `GameTree.positionalOutcome`.

The supporting vocabulary every later proof leans on:

| name | Meaning |
|------|---------|
| `size` | structural size (`Leaf = 1`, `Node = 1 + head + Σ tail`); `size_pos`, `size_mem_children_lt` feed well-founded recursion. |
| `Subtree s g` | `s` occurs inside `g` (reflexive / in head / in a tail child); `Subtree.trans` = "a subgame of a subgame is a subgame". |
| `strong_induction` | to prove `motive g`, handle `Leaf` and each `Node` given the motive for **every** child. Stronger than the default recursor (which gives IH on the head only) — exactly what backward induction needs. |

`strong_induction` is the workhorse: `value`, `outcome`, and every zero-sum
invariant are proved by it.

---

## 2. Backward-induction value

File: [`BackwardInduction.lean`](../../EconCSLib/GameTheory/ExtensiveGame/BackwardInduction.lean)

```lean
mutual
  def value : GameTree N U → (N → U)
    | Leaf p => p
    | Node m h t => List.argMaxOn (fun v => v m) (value h) (valueList t)
  def valueList : List (GameTree N U) → List (N → U)
    | [] => [] | x :: xs => value x :: valueList xs
end
```

| name | Minimal assumptions | Meaning |
|------|--------------------|---------|
| `value g` | `[TotalPreorder U] [DecidableLE U]` | BI value vector: at a `Node`, the mover picks a child maximizing *their own* coordinate. |
| `value_Node_ge` | same | the mover's coordinate of `value (Node …)` dominates every child's. |
| `value_Node_eq_some_child_value` | same | `value (Node …)` *is* the value of some child (the argmax). |

Decidable comparison lets `List.argMaxOn` select a maximizing child.
The two node lemmas prove optimality and attainment respectively.

---

## 3. Strategies, outcome, and the BI strategy

File: [`GameTreeSPE.lean`](../../EconCSLib/GameTheory/ExtensiveGame/GameTreeSPE.lean)

```lean
def Strategy (N U) := (m : N) → (h : GameTree N U) → (t : List (GameTree N U)) →
  { c : GameTree N U // c ∈ h :: t }
def outcome (σ : Strategy N U) : GameTree N U → (N → U)
def optStrategy : Strategy N U          -- picks an argmax child at every node
def IVariant (i) (σ σ') : Prop          -- σ, σ' agree on every node with mover ≠ i
```

| name | Minimal assumptions | Meaning |
|------|--------------------|---------|
| `Strategy N U` | none | A **global** child-selector at every `(mover, head, tail)`, bundled with the membership proof. Covers all players at once. |
| `outcome σ g` | none | The leaf payoff reached by following `σ` from `g` (well-founded on `size`). |
| `optStrategy` | `[TotalPreorder U] [DecidableLE U]` | Picks a child whose value equals the node value. |
| `IVariant i σ σ'` | none | `σ'` is a unilateral deviation by player `i` only. |
| `outcome_optStrategy_eq_value` | `[TotalPreorder U] [DecidableLE U]` | the bridge: `outcome optStrategy g = value g`. |

A single `Strategy` is **player-agnostic** (one function for all movers); a
"player-`i` strategy" is conceptualised as its behaviour on `mover = i` nodes,
and `IVariant i` captures "change only player `i`'s choices". `outcome` is a
tree walk; `outcome_optStrategy_eq_value` is the load-bearing lemma that lets
every value fact transfer to an actual play.

---

## 4. Subgame perfection for structural strategies

Consider the same decision subtree reached after two different actions at
the root. A `GameTree.Strategy` sees the same arguments in both cases.
It must select the same child. A position-indexed strategy can make two
different choices.

| Predicate | Scope of the unilateral-deviation comparison |
|---|---|
| `IsNashEquilibrium σ g` | At the root of the given tree |
| `IsSubgamePerfectOn σ g` | At each subtree of the given tree |
| `IsSubgamePerfect σ` | At every tree |

[`GameTreeSPE`](../../EconCSLib/GameTheory/ExtensiveGame/GameTreeSPE.lean)
proves `optStrategy_isSubgamePerfect` by strong induction.
At a node owned by the deviator, `value_Node_ge` bounds the value of the
chosen child. At every other node, `IVariant` forces the same child.
`Kuhn_exists_SPE` packages this selector and its proof.

[`GameTreeNE`](../../EconCSLib/GameTheory/ExtensiveGame/GameTreeNE.lean)
specializes the result to a root with `Kuhn_exists_SPE_on`
and `Kuhn_exists_NE`. The strategic form uses the same structural strategy
space in `toStrategicGame_nash_iff_isNashAt`.

[`GameTreePositional`](../../EconCSLib/GameTheory/ExtensiveGame/GameTreePositional.lean)
relates this to the standard definition. A `PositionalStrategy` chooses a
child index from the index path of the node, so equal children of one node
are distinct positions. `IsStandardSubgamePerfect τ g` compares, at every
position of `g`, against every history-dependent deviation that agrees with
`τ` at the other players' positions of `g`.
`Strategy.RealizedBy.isSubgamePerfectOn_iff` proves that
`IsSubgamePerfectOn σ g` holds exactly when a position-indexed reading of `σ`
is standard subgame-perfect on `g`, and `Kuhn_exists_standardSPE` gives pure
standard SPE existence. `IsStandardNashEquilibrium τ g` asks the same at the
root only; `IsStandardSubgamePerfect.toStandardNashEquilibrium` proves SPE
implies NE for position-indexed strategies,
`Strategy.RealizedBy.isNashEquilibrium_iff` is the corresponding Nash bridge,
and `Kuhn_exists_standardNE` gives pure standard NE existence. Structural
subgame-perfect strategies form a subset of the standard ones: a standard
equilibrium that selects different child **values** at two equal subtrees
cannot be structural. Different indices selecting equal children can still
realize one structural strategy. With ties, the restriction to structural
strategies can exclude equilibrium outcomes. At two occurrences of the same
subtree, the mover may be indifferent between outcomes that give an earlier
player different payoffs.

## 5. Zero-sum specialization — Zermelo determinacy

File: [`Zermelo.lean`](../../EconCSLib/GameTheory/ExtensiveGame/Zermelo.lean)

This is the only GameTree file that uses `ℚ`: zero-sum needs sums and negation.

```lean
def IsZeroSum : GameTree (Fin 2) ℚ → Prop        -- payoffs sum to 0 at every leaf
def value₀ (g) : ℚ := (value g) 0  -- player 0's value
```

| name | Minimal assumptions | Meaning |
|------|--------------------|---------|
| `IsZeroSum g` | `Fin 2`, `ℚ` | `p 0 + p 1 = 0` at every leaf (propagated over the tree). |
| `IsZeroSum.of_subtree` | same | zero-sum is inherited by every subgame. |
| `value_zero_sum` | same | the BI value vector is zero-sum: `value g 0 + value g 1 = 0`. |
| `value_one_eq_neg_value₀` | same | `value g 1 = -value₀ g`. |
| `outcome_zero_sum` | same | **any** strategy's terminal outcome is zero-sum. |
| `value₀_Node_zero_isMax` / `value₀_Node_one_isMin` | same | player 0 maximizes `value₀` at their nodes; player 1 minimizes it at theirs. |
| `value₀_eq_outcome_and_zeroSum` | same | packaging: `optStrategy` realizes `value₀`, value vector is zero-sum. *Not* a minimax statement. |
| **`zermelo_determinacy`** | same | **determinacy / saddle value** (below). |
| `zermelo_exists_pure_SPE` / `_NE` | same | `Fin 2`/`ℚ` instances of Kuhn existence — **no** zero-sum hypothesis needed. |

```lean
theorem zermelo_determinacy (g : GameTree (Fin 2) ℚ) (hzs : IsZeroSum g) :
    (∀ σ', IVariant 1 optStrategy σ' → value₀ g ≤ outcome σ' g 0) ∧   -- P0 secures ≥ value₀
    (∀ σ', IVariant 0 optStrategy σ' → outcome σ' g 0 ≤ value₀ g)     -- P1 caps  ≤ value₀
```

`zermelo_determinacy` is **the genuine Zermelo content**: `optStrategy` is a
saddle point with value `value₀ g`. Player 0, playing `optStrategy`, secures at
least `value₀ g` against every opponent play; player 1, playing `optStrategy`,
holds player 0 to at most `value₀ g`. The two directions come from
`optStrategy_isSubgamePerfect` at `i = 1` and `i = 0` respectively, with the
player-0 side closing via `outcome_zero_sum` (`outcome σ' g 0 = -outcome σ' g 1`).

Existence of a subgame-perfect equilibrium uses only order and decidable
comparison. The two opposing value bounds use the zero-sum hypothesis.

## Relation to the Arena framework

An `Arena` allows cycles and merging paths. Its typed histories retain
action occurrences. `FiniteArenaExtraction` relates a state and a finite
tree through explicit extraction evidence. `ExtractsGameTree.spe_on_to_nash_at`
uses subgame perfection in the extracted tree.

## Finite execution and approximation

For a finite history model import `Interface.Execution.Finite`. A terminal
history is absorbing. A nonterminal history at the cutoff still contributes
to unfinished mass. For example, a payoff bounded in absolute value by 2
and unfinished mass 1/8 give error radius 1/4 for a stopped estimator
that pays zero on unfinished histories. A small radius alone does not
establish almost-sure termination. `searchTruncation_sound` says that a
successful bounded search met the tolerance; it does not bound the error
against later horizons. For the horizon-indexed payoffs of
`ContinuationTruncation` such a bound also needs terminal agreement: a
terminated prefix must keep its payoff when it is extended. Supply the
convergence hypothesis when requesting an unbounded search.

Use `FiniteLaw.expect` to interpret rational weights in the payoff carrier.
`FiniteLaw.Equivalent.expect` allows a frontend to split or reorder atoms for a fixed observable.
A policy inspecting a child’s atom list must separately respect this equivalence. Distinct child
occurrences can affect a path-dependent policy even if their subtrees agree.

A conditional continuation keeps the entire prefix. An impossible observation
returns `none`. Infinite-trajectory results require a separate import of
`Execution.InfiniteTrajectory` and explicit law hypotheses.
