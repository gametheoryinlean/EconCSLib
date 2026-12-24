# EconCSLib

[![Build](https://github.com/gametheoryinlean/EconCSLib/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/gametheoryinlean/EconCSLib/actions/workflows/build.yml)
[![API reference](https://img.shields.io/badge/docs-API_reference-blue.svg)](https://gametheoryinlean.github.io/econcslib_doc/)
[![Knowledge blueprint](https://img.shields.io/badge/blueprint-knowledge_base-blue.svg)](https://gametheoryinlean.github.io/blueprint/)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache_2.0-green.svg)](LICENSE)

EconCSLib is a [Lean 4](https://lean-lang.org/) library and cross-linked
knowledge base for computational economics, built on
[Mathlib](https://github.com/leanprover-community/mathlib4).

Our goal is a coherent, reusable foundation for the field: definitions that
compose across game theory, social choice, market design, and mechanism design,
with the classical theorems proved on top of them. EconCSLib is not a
collection of isolated theorem ports, and this initial public release does not
attempt complete coverage.

The library comes in two parts:

- **The Lean library.** `import EconCSLib` is the stable surface. It contains
  no `sorry` and no deferred proofs.
- **The knowledge blueprint.** A browsable map of the field that records both
  the formalized material and the mathematical targets that still need Lean
  implementations, each linked to its sources and to the Lean declarations that
  exist.

## What's inside

| Area | Modules | Highlights |
|------|---------|------------|
| Strategic games | [`GameTheory/StrategicGame/`](EconCSLib/GameTheory/StrategicGame) | Nash equilibrium, dominance and IESDS, potential games, ESS, correlated equilibrium; existence of mixed Nash equilibria in finite games; zero-sum matrix games, the minimax theorem, and fictitious play |
| Extensive games | [`GameTheory/ExtensiveGame/`](EconCSLib/GameTheory/ExtensiveGame) | finite game trees, backward induction, and subgame-perfect equilibrium; Zermelo's determinacy theorem; a state-space `Arena` model with a payoff-free structural core |
| Coalitional games | [`GameTheory/CoalitionalGame/`](EconCSLib/GameTheory/CoalitionalGame) | transferable-utility games, the core, and the Shapley value with its axioms |
| Social choice | [`SocialChoice/Voting/`](EconCSLib/SocialChoice/Voting) | Arrow's impossibility theorem, the Muller–Satterthwaite and Gibbard–Satterthwaite theorems, voting rules |
| Fair division | [`SocialChoice/FairDivision/`](EconCSLib/SocialChoice/FairDivision) | cut-and-choose, Dubins–Spanier, and envy-free existence for divisible goods; round-robin, envy-cycle elimination, EFX, and MMS for indivisible goods |
| Matching | [`MarketDesign/Matching/`](EconCSLib/MarketDesign/Matching) | Gale–Shapley stability and proposer-optimality, the rural hospitals theorem for balanced full-preference markets, the lattice of stable matchings |
| Mechanism design | [`MechanismDesign/Auction/`](EconCSLib/MechanismDesign/Auction) | VCG, Myerson's lemma, Vickrey and first-price auctions, optimal single-item auctions, knapsack auctions |
| Foundations | [`Foundation/`](EconCSLib/Foundation) | preferences, profiles, utility theory, lotteries, the von Neumann–Morgenstern axioms, and the `CostM` cost monad |
| Supporting mathematics | [`Math/`](EconCSLib/Math) | Scarf, KKM, and Brouwer; Farkas, Fourier–Motzkin, and Perron–Frobenius; LP strong duality; Loomis' theorem and minimax; exact finite probability |

The [API reference](https://gametheoryinlean.github.io/econcslib_doc/) documents
every declaration. The
[knowledge blueprint](https://gametheoryinlean.github.io/blueprint/) shows how
the results depend on one another and what is still open.

## Getting started

Install Lean by following the
[Lean community instructions](https://leanprover-community.github.io/get_started.html),
then:

```bash
git clone https://github.com/gametheoryinlean/EconCSLib.git
cd EconCSLib
lake exe cache get
lake build
```

`lake exe cache get` downloads Mathlib's precompiled files. Skipping it makes
the first build very slow.

### Imports

```lean
module

import EconCSLib
```

The root import is the stable library. Two further trees are opt-in and are
never imported by it:

- [`EconCSLib/Examples/`](EconCSLib/Examples) holds worked examples such as the
  prisoner's dilemma, matching pennies, the centipede game, and tic-tac-toe.
  Build them with `lake build EconCSLib.Examples`.
- [`EconCSLib/OpenProblem/`](EconCSLib/OpenProblem) holds experimental
  statements of open problems, such as the existence of EFX allocations.

### Using EconCSLib as a dependency

Add the following to your `lakefile.toml`, and use the same Lean toolchain as
this repository's [`lean-toolchain`](lean-toolchain):

```toml
[[require]]
name = "EconCSLib"
git = "https://github.com/gametheoryinlean/EconCSLib.git"
rev = "main"
```

The [Lean 4.36 migration guide](docs/design/lean-style-migration.md) lists
changes to module paths, declaration names and finite probability coordinates.

### Extensive-form games

Extensive-form games have two representations: a general state-space `Arena`
model and a finite perfect-information `GameTree` model. The
[extensive-game design notes](docs/design/extensive_game.md) describe both.

## Documentation

- [API reference](https://gametheoryinlean.github.io/econcslib_doc/):
  generated from the Lean source with
  [doc-gen4](https://github.com/leanprover/doc-gen4).
- [Knowledge blueprint](https://gametheoryinlean.github.io/blueprint/):
  generated from [`docs/knowledge/`](docs/knowledge).
- [`docs/design.md`](docs/design.md): architecture and contribution rules.
- [`docs/design/`](docs/design): focused API notes for individual areas.
- [`docs/research/`](docs/research): selected mathematical design and
  proof-strategy notes.
- [`docs/maintainers/`](docs/maintainers): reproducible publishing workflows.
- [`AGENTS.md`](AGENTS.md): supplemental guidance for coding agents.

## Contributing

Contributions are welcome: definitions, proofs, documentation, and blueprint
nodes are all useful. Read [`CONTRIBUTING.md`](CONTRIBUTING.md) first, then
browse the [issue tracker](https://github.com/gametheoryinlean/EconCSLib/issues)
or start a
[discussion](https://github.com/gametheoryinlean/EconCSLib/discussions) for
broader mathematical or architectural proposals.

Before opening a pull request, run:

```bash
lake build
lake build EconCSLib.Examples
python3 scripts/check_mathlib_warnings.py
python3 scripts/check_lean_placeholders.py EconCSLib EconCSLib.lean
git diff --check
```

## AI assistance

AI tools have assisted with routine proof engineering, maintenance, and
documentation. Domain contributors remain responsible for reviewing
mathematical models, theorem statements, and public API decisions.

## Relationship to nikhgarg/EconCSLib

[nikhgarg/EconCSLib](https://github.com/nikhgarg/EconCSLib) is a separate
project with the same name that was developed independently and concurrently.
That project focuses on AI-assisted, paper-by-paper formalization of Economics
and Computation research, together with workflows for human review of the
translation from papers into Lean. This project focuses on the human curation,
with AI assistance, of reusable definitions, theorems, and a cross-linked
knowledge base for the field. The projects are complementary but are not
affiliated.

## History

EconCSLib grew out of a game-theory formalization project at Xiamen University
Malaysia. See [`docs/HISTORY.md`](docs/HISTORY.md) for a concise project
history.

## Coordinators

Alphabetical by surname:

* [Bei Xiaohui](https://github.com/xbei) (NTU)
* Fu Hongfei
* [Ma Jiajun](https://github.com/jiajunma) (XMU)
* [Jing Zhan](https://github.com/zhanquen) (SJTU)

## Maintainers

* [Lyu Yuwei](https://github.com/lyw-ops)

## Contributors

[Wang Haocheng](https://github.com/hcWang942),
[Xing2222](https://github.com/Xing2222),
[Li Kai](https://github.com/Li-ba-by),
[Oh Siew Zher](https://github.com/Szher111),
[Ma Yuxuan](https://github.com/ma-yuxuan),
[Luo Yiding](https://github.com/matlyd),
[Timothy Wan](https://github.com/saddle196883) (NUS),
[ARTHURCHOU](https://github.com/ARTHURCHOU),
[abc12321](https://github.com/abc12321),
[Hennessy](https://github.com/Hennessyyyyy),
[XGCC666](https://github.com/XGCC666),
[Zli-Math](https://github.com/Zli-Math).

## References

- Maschler, Solan, Zamir, *Game Theory* (Cambridge University Press, 2013)
- Nisan, Roughgarden, Tardos, Vazirani, *Algorithmic Game Theory* (Cambridge
  University Press, 2007)
- Laraki, Renault, Sorin, *Mathematical Foundations of Game Theory* (Springer,
  2019)
- Krishna, *Auction Theory*, 2nd ed. (Academic Press, 2009)

## License and citation

EconCSLib is released under the [Apache License 2.0](LICENSE); third-party
attributions are listed in [`NOTICE`](NOTICE). If you use EconCSLib in your
work, please cite it using [`CITATION.cff`](CITATION.cff).
