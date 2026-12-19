# Extensive-game module guide

Use the module names below as explicit imports. Canonical modules provide
recommended interfaces. Frontends provide concrete representations.
Internal modules support the implementation. Historical modules retain
distinct semantics. Experimental modules expose additional hypotheses and
can change independently of the stable import.

The [checked signatures](../../scripts/efg_api.json) specify selected API
commitments independently of these labels. The audit discovers modules from
the source tree, including modules outside the root import.

| Module | Status | Responsibility |
|---|---|---|
| `EconCSLib.GameTheory.ExtensiveGame.BackwardInduction` | Frontend | Computable structural backward-induction values |
| `EconCSLib.GameTheory.ExtensiveGame.Basic` | Internal | State-payoff `ExtensiveGame` compatibility carrier over `Structural.Basic` |
| `EconCSLib.GameTheory.ExtensiveGame.BehaviorStrategy` | Historical | Opt-in real simplex profiles and conditional subgame transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Compiler.FiniteImperfectObserved` | Frontend | Compact imperfect-information to observed/chance EFG compilation |
| `EconCSLib.GameTheory.ExtensiveGame.Compiler.GameTreeObserved` | Historical | Endpoint-observed compiler preserving old endpoint policies |
| `EconCSLib.GameTheory.ExtensiveGame.Compiler.GameTreeOccurrenceObserved` | Frontend | Canonical root-bound occurrence-sensitive tree compiler and pure standard SPE |
| `EconCSLib.GameTheory.ExtensiveGame.Compiler.StochasticGameTreeObserved` | Frontend | Stochastic-tree to occurrence-sensitive observed-chance compilation |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.CompletePlay` | Canonical | Measure-free history-rooted legal complete plays and terminal absorption |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.CertifiedPathApproximation` | Internal | Exact rational centers, declared approximation radii, scheme intervals, and least-horizon searches over coherent state/event prefix laws |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ConditionalContinuation` | Internal | Exact positive-fiber conditioning and continuation on complete Arena histories and state/event prefixes, with explicit zero-mass failure |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationTruncation` | Internal | Exact continuation stopped centers, unfinished masses, error radii, and horizon searches from absolute state/event prefixes |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.DiscountedPathUtility` | Internal | Exact first-H discounted state/event rewards, geometric tail radii, vanishing proofs, and least positive-tolerance horizons |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectiveKernelBehavioralProfile` | Internal | Effective kernel presentation and behavioral profile assembly with finite abstract/realization laws, fixed chance laws, terminal decisions, and coherent prefix execution |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectivePathLaw` | Internal | Coherent all-horizon state/event prefix-law queries, exact coordinate laws, and Boolean cylinder masses |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.EffectivePathUtility` | Internal | Exact rational prefix expectations and horizon-invariance for cylinder observables on coherent state/event path-law queries |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.FiniteCompleteEventPath` | Internal | Finite laws of on-demand terminal-absorbing complete event and state paths from bounded execution and positive-support termination certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.FiniteObservation` | Internal | Exact coordinate, tail, arbitrary-horizon, fresh-clock restart, and absolute prefix-splicing laws for state/event histories |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.HistoryKernel` | Internal | Executable state/event history policies, terminal-aware action results, and absolute-clock finite-prefix laws |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelArena` | Internal | Discrete stochastic arena and policy kernel |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelTrajectory` | Internal | Discrete policy execution, traces, and coupling transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ObservedChance` | Internal | Direct finite event-history execution from original observed behavioral and chance laws with explicit terminal decisions |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.PrunedConditionalContinuation` | Internal | Drop zero-mass branches before continuing an observation |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.RealizedInformation` | Internal | Executable finite abstract-action selection, prefix-dependent realization, and compilation to event-history policies |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.FiniteCompletePath` | Internal | On-demand terminal-absorbing complete paths from bounded exact history laws and explicit positive-support termination certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.FinitePayoff` | Internal | Exact rational finite-horizon expectations and stopped payoffs on complete histories and state/event prefixes |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.History` | Internal | `ExtensiveGame.unfold` payoff-aware adapter over structural histories |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory` | Canonical | Finite marginals and explicit hypotheses on a supplied path measure |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Length` | Canonical | Uniform length and `Acc`-based structural well-foundedness certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Objective` | Canonical | History-sensitive terminal and complete-path outcomes |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Reachability` | Internal | `ExtensiveGame.IsReachable` payoff-aware adapter over structural reachability |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.StochasticExecution` | Canonical | Terminal-aware bounded execution with exact rational weights |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.StoppedExecution` | Canonical | Terminal-aware deterministic bounded execution |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Truncation` | Internal | Exact stopped-payoff centers, unfinished-mass radii, budgeted search, and proof-guarded least-horizon search |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.TruncationBound` | Canonical | Finite-horizon error guarantee under terminal payoff bounds |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSG` | Frontend | Compact simultaneous stochastic game and weak-serialization contract |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSGBehavioralSerialization` | Frontend | Reusable strategic bridge for weak serializers |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.FOSGContinuation` | Frontend | Macro-root continuation and Nash transfer |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.Core` | Internal | Serialized micro-state/game construction |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.Equilibrium` | Internal | Finite-horizon Nash transfer from the witness |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.MacroLaw` | Internal | Exact one-macro-step law |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.Policy` | Internal | Source and target policy compilation |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.Trajectory` | Internal | Iterated micro/macro trace law |
| `EconCSLib.GameTheory.ExtensiveGame.FOSG.Sequentialization.Witness` | Internal | Weak-serialization certificate assembly |
| `EconCSLib.GameTheory.ExtensiveGame.FiniteArenaExtraction` | Frontend | Assumption-explicit Arena-to-tree extraction relation |
| `EconCSLib.GameTheory.ExtensiveGame.GameTree` | Frontend | Finite no-chance inductive tree syntax |
| `EconCSLib.GameTheory.ExtensiveGame.GameTreeNE` | Historical | Root Nash and endpoint-policy restriction theorems |
| `EconCSLib.GameTheory.ExtensiveGame.GameTreePositional` | Canonical | Path-indexed pure profiles and the structural equilibrium bridge |
| `EconCSLib.GameTheory.ExtensiveGame.GameTreeSPE` | Historical | Global structural endpoint-policy optimality |
| `EconCSLib.GameTheory.ExtensiveGame.GameTreeStrategicForm` | Historical | Endpoint-plan strategic-form extraction |
| `EconCSLib.GameTheory.ExtensiveGame.ImperfectInformation` | Frontend | Compact finite-state information-labeled syntax |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Compilation.Discrete` | Canonical | Finite tree compilers and serialization of simultaneous moves |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Core` | Canonical | Typed history, bounded policies and controlled information certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Equilibrium.Analytic` | Canonical | Measurable utilities, conditioning and absolute-clock continuation |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Equilibrium.Discrete` | Canonical | Pure and finite-law equilibrium, bounded Kuhn realization and transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Analytic` | Canonical | Measurable kernels, policy assembly and finite-law representations |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite` | Canonical | Bounded deterministic and finite-law execution facade |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Infinite` | Canonical | Discrete path measures with caller-supplied marginal and legality certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Objective` | Canonical | History objectives, prefix topology and winning predicates |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Preservation` | Canonical | Typed contracts for structural transport, simulation and law realization |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Relations.Discrete` | Canonical | Structural maps, refinements and weak simulations of finite-law policies |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Restart` | Canonical | Fresh-clock transfers under compatible profiles and unilateral deviations |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.StructuralCore` | Canonical | Six-module structural facade for Arena, reachability, typed histories, complete plays, and payoff-free observed control |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Winning` | Canonical | Pathwise and strategic winning with finite and well-founded determinacy |
| `EconCSLib.GameTheory.ExtensiveGame.Interface.Winning.Stochastic` | Canonical | Winning under a supplied probability law on discrete paths |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Behavior` | Canonical | Information-indexed behavioral profiles and history policies |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.BehaviorMorphism` | Canonical | Strict behavioral transport and Nash equivalence |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.BehaviorRefinement.Execution` | Canonical | Behavioral execution and directional Nash transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.BehaviorRefinement.Structural` | Canonical | Chance-aware refinement and strategy lifting |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Chance` | Canonical | Normalized chance kernels and chance isomorphisms |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Continuation` | Canonical | Pure/behavioral compilation to continuation forms |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled` | Canonical | Observation-free decision core, optional private/public observation extension, represented strategy coordinates, bijective player relabeling, pure-profile reindexing, and external root presentations |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.AnalyticLaw` | Internal | Payoff-aware observed kernel adapter to controlled complete-history path semantics |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.DiscreteLaw` | Internal | Forget-payoff adapter from `ObservedChanceGame` to discrete controlled chance |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.Infrastructure` | Internal | `ObservedGame` projection and legacy recall/quasistrategy compatibility lemmas |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Compat.Morphism` | Internal | Payoff-aware strict-isomorphism commuting square and legacy-Iso projection |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure` | Canonical | Declaration-free aggregate facade for controlled execution, well-formedness, subgame, finite, quasistrategy, recall, and winning infrastructure |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Core` | Canonical | Reachable no-chance mover helpers, pure-profile history execution, and player-strategy play compatibility |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Finite` | Canonical | Uniform history-length, finite reachable-action/represented-information, and finite-EFG certificate package |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Quasi` | Canonical | Objective-free quasistrategy permissions, refinement, and play compatibility |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Recall` | Canonical | Personal decisions, own-decision histories, classic recall, event-clock signal/public recall, optional silent-event trace builders, no-absent-mindedness, and recall certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.Subgame` | Canonical | Occurrence-sensitive continuations, lawful/complete subgame systems, and bijective player-relabel transport |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.WellFormed` | Canonical | Raw strategy comparison, represented-information certificates and optional mover normalization |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law` | Canonical | Per-root lawful complete-path marginals, measurable interpretations, honest history-transform/terminal-history laws, execution-coherence certificates, realizations, and strict-Iso bridges |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law.Discrete` | Canonical | Payoff-free discrete chance kernels, raw `BoundedHistoryLawFamily`, and normalized/legal/absorbing/executor-consistent `CertifiedBehavioralExecutionLaw` |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law.DiscretePath` | Canonical | Supplied discrete behavioral complete-path laws with exact executable `FiniteLaw` marginal and legality certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism` | Canonical | Declaration-free aggregate facade for payoff-free structural, lawful-subgame, recall, and objective-semantics morphism leaves |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Core` | Canonical | Payoff-free Hom, information refinement, strict Iso, carrier/history/action/strategy maps, root-presentation comparison, inverse, and Iso algebra |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Objective` | Canonical | Pure execution and terminal-objective transport under strict Iso and directional information refinement, each with an explicit objective-compatibility square |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Recall` | Canonical | Strict-Iso preservation of personal decisions, own-decision histories, event-clock signal histories, and classic/event-clock private/public recall |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Morphism.Subgame` | Canonical | Strict-Iso preservation of occurrence-sensitive continuation, lawful roots, and selected/complete subgame systems |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Semantics` | Canonical | Concrete pure terminal/path-objective continuation and SPE plus payoff-free evaluator-relative continuation transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.DeferredSampling.Core` | Internal | Fresh information keys and finite table laws |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.DeferredSampling.Execution` | Internal | Fresh-query execution equivalence |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.DeferredSampling.Realization` | Internal | Deferred behavioral/mixed continuation transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.FiniteMeasureStrategy` | Internal | Executable finite joint pure-profile laws and exact marginal, outcome, and complete-path pushforwards |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.FinitePureNash` | Internal | Executable finite-horizon Nash checking over the original root-bound pure strategy and unilateral-deviation spaces |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.FiniteUnfolding` | Canonical | Finite occurrence-sensitive reachable-history extraction with strict structural, root/subgame, recall, chance, strategy/update, and bounded-history-law preservation |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Game` | Canonical | State-payoff observed-game information, two-way payoff attachment/erasure, bijective player/payoff reindexing, external root presentations, and compatibility names for controlled lawful systems |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.General` | Canonical | Finite rational laws over behavioral plans |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.InfiniteExecution` | Internal | Index a supplied path law by a behavioral policy and specialize the initial marginal |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Kuhn` | Canonical | Finite hypotheses and behavioral-to-mixed realization |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Core` | Internal | Posterior products and recall identities |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Execution` | Internal | Sequential posterior execution equality |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Posterior` | Internal | Posterior conditioning of complete plans |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.KuhnConditioning.Realization` | Internal | Root-scoped mixed-to-behavioral law transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.LawEquivalence` | Canonical | Bounded complete-history-law realizations and terminal/payoff pushforwards |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Mixed` | Canonical | Mixed complete plans and bounded mixed execution |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Continuation` | Canonical | Total continuation and lawful-system transport |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Inverse` | Internal | Inverse structural transport proofs |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Operational` | Canonical | Exact finite execution transport |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Structural` | Canonical | Strict observed-EFG isomorphism structure |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.MorphismHierarchy` | Canonical | Relation hierarchy and agreement regressions |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.PerfectRecall` | Internal | Legacy `ObservedGame` classic-recall names and strict-Iso adapters projected from payoff-free theory |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Quasi` | Internal | Legacy `ObservedGame` quasistrategy names projected from the payoff-free implementation |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Realization` | Canonical | Law-valued behavioral realization adapters |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Refinement.Core` | Canonical | Pure bounded execution and directional Nash transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Refinement.Structural` | Canonical | Information-refinement structure and maps |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Refinement.Termination` | Canonical | Termination-certified refinement transfer |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.SPE` | Canonical | Total pure execution, lawful-root and standard SPE |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.SemanticMode` | Canonical | Lightweight strategy/chance semantic classification tags |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.Semantics` | Canonical | State-payoff `ObservedGame` adapter for controlled evaluator-relative continuation semantics |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.SignalRecall` | Internal | Payoff-aware `ObservedGame` projections of event-clock signal/public recall and recall certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.StrategyBridge` | Canonical | Uniform public navigation across strategy modes |
| `EconCSLib.GameTheory.ExtensiveGame.Observed.WellFormed` | Canonical | Full information representation, decision coherence, and structural finite-EFG certificates |
| `EconCSLib.GameTheory.ExtensiveGame.PositionalSolver` | Frontend | Executable last-maximizer solver for standard positional SPE |
| `EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.KernelWeakSimulation` | Internal | Positive-fuel weak/stuttering kernel simulation |
| `EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.Morphism` | Internal | Arena homomorphism, simulation, bisimulation, and weak simulation |
| `EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.StochasticNaturality` | Canonical | Exact finite-law history-execution naturality under strict arena isomorphisms |
| `EconCSLib.GameTheory.ExtensiveGame.Relations.Preservation` | Experimental | Comparison of relation strengths and candidate coupling and compiler certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.Conditioning` | Internal | Constructive continuation-kernel finite marginals and raw positive-prefix conditional-law bridge |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.FiniteConditioning` | Internal | Semantic compatibility for exact finite-posterior continuation, analytic partial trajectories, and absolute-path marginals |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.Observed` | Internal | Absolute/fresh continuation outcomes and equilibrium |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.ObservedConditioning` | Internal | Supplied positive-prefix conditional laws and expectations |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.Path` | Internal | Absolute-prefix analytic continuation paths |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Equilibrium.EffectivePathUtility` | Internal | Effective simple-observable expectation certificates for the existing analytic path-utility integral |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Equilibrium.FinitePayoff` | Internal | Semantic compatibility for exact rational Arena history and KernelArena state/event prefix payoffs, unfinished mass, and truncation bounds |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Equilibrium.Outcome` | Internal | Path utilities, Nash, termination, and payoff convergence |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Arena` | Internal | Non-atomic analytic arena and discrete embedding |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.CertifiedPathApproximation` | Internal | State-path semantic certificates identifying exact prefix centers and deriving true interval/search error bounds from pointwise uniform approximation |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.DiscreteBridge` | Internal | Exact discrete-path/analytic-path coherence |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.EffectivePathLaw` | Internal | Analytic finite-marginal semantics for coherent executable state/event path-law queries, including direct tail-event and tail-state prefix bridges |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Endpoint` | Internal | Supplied analytic endpoint kernels with exact iteration certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.EventPath` | Internal | Joint state/action event-path execution |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Execution` | Internal | Legal terminal-aware analytic one-step policy |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteCompleteEventPath` | Internal | Analytic prefix and coordinate semantics for bounded terminal-absorbing complete event-path laws |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteExecution` | Internal | Semantic compatibility for executable one-step, arbitrary finite-prefix, and state/event coordinate laws under local analytic realization |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteRealizedInformation` | Internal | Exact analytic correspondence for finite abstract-action selection and prefix-dependent finite realization |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.HistoryPath` | Internal | Prefix-dependent state-history policy execution |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.ObservedEvent` | Internal | Fixed information-indexed event policies |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.RealizedInformation` | Internal | Abstract action realization for observed event policies |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.StatePath` | Internal | Supplied infinite state law and exact prefix/coordinate marginals |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Countable` | Internal | Effective countable information and action selectors with supplied analytic laws |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.FiniteExecution` | Internal | Semantic compatibility for direct observed-chance action laws, bounded event prefixes, and complete finite state-prefix marginals |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.KernelBridge` | Internal | Complete-history lift of finite rational behavioral and chance laws |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Measurable` | Internal | Explicit uncountable observed-chance presentation |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.MeasurableHistory` | Internal | Explicit measurable complete-history model |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.ProfileAssembly` | Internal | Exact compilation after splitting and reassembling finite-law profiles |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.Realized` | Internal | Explicit observed-chance realization certificate |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.Core` | Internal | Non-atomic observed kernel-valued strategy presentation |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.EffectiveBehavioralProfile` | Internal | Weighted-Dirac realization of effective kernel profiles, compiled-policy equality, and exact finite event/state-prefix analytic marginals |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.ProfileAssembly` | Internal | Measurable player profiles with executable role decisions and deviations |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Assembly` | Internal | Baseline-and-deviation compatibility assembly |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Certificates` | Internal | Raw step/action/path restart certificates |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Core` | Internal | Root-event normalization and finite splicing |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Equilibrium` | Internal | Transfer of bounded and eventual-payoff equilibria under deviation-complete state-law compatibility |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Factorization` | Internal | Statistic and information-rebase certificate constructors |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.FiniteExecution` | Internal | Semantic compatibility for fresh-clock, absolute-clock, and spliced executable restart prefixes at every horizon |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Observed` | Internal | Observed-profile restart compatibility and effective-profile finite marginals for continuation event/state, fresh-restart state, and normalized continuation event laws |
| `EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Trajectory` | Internal | Spliced trajectory and finite-prefix laws |
| `EconCSLib.GameTheory.ExtensiveGame.StochasticGameTree` | Frontend | Finite stochastic occurrence-sensitive tree syntax |
| `EconCSLib.GameTheory.ExtensiveGame.Strategy` | Historical | State-indexed Arena strategies without observed information |
| `EconCSLib.GameTheory.ExtensiveGame.Structural.Basic` | Canonical | Minimal payoff-free `Arena` and `ControlledGame` carriers |
| `EconCSLib.GameTheory.ExtensiveGame.Structural.History` | Canonical | Typed finite histories and payoff-free Arena/controlled-game unfolding |
| `EconCSLib.GameTheory.ExtensiveGame.Structural.Reachability` | Canonical | Finite Arena reachability and controlled-game initial reachability |
| `EconCSLib.GameTheory.ExtensiveGame.Subgame` | Historical | State re-rooting and reachable-state restriction |
| `EconCSLib.GameTheory.ExtensiveGame.Winning.Basic` | Canonical | Complete-play winning conditions, prefix decisions, and robust pure winning strategies |
| `EconCSLib.GameTheory.ExtensiveGame.Winning.BasicCompat` | Internal | Legacy payoff-aware winning-strategy compatibility layer |
| `EconCSLib.GameTheory.ExtensiveGame.Winning.Chance` | Canonical | Almost-sure winning under discrete infinite history laws |
| `EconCSLib.GameTheory.ExtensiveGame.Winning.Determinacy` | Canonical | Logical determinacy predicates, imperfect-information boundary, finite determinacy, and well-founded perfect-information two-player zero-sum determinacy with explicit finite action and terminal-winner data |
| `EconCSLib.GameTheory.ExtensiveGame.Winning.DeterminacyCompat` | Internal | Legacy `ObservedGame` determinacy packages and well-formedness bridges |
| `EconCSLib.GameTheory.ExtensiveGame.Winning.Topology` | Canonical | Complete-play agreement cylinders, prefix topology, and measurable prefix objectives |
| `EconCSLib.GameTheory.ExtensiveGame.Zermelo` | Frontend | Chance-free finite two-player zero-sum tree theorem |
| `EconCSLib.GameTheory.ExtensiveGame.ZeroSumGameTreeWithChance` | Frontend | Exact rational binary chance-tree value and saddle algorithms |
| `EconCSLib.GameTheory.GameForm` | Canonical | Governed aggregate for representation-neutral semantics |
| `EconCSLib.GameTheory.GameForm.Basic` | Canonical | Deterministic game forms, morphisms, and Nash transfer |
| `EconCSLib.GameTheory.GameForm.Continuation.Core` | Canonical | Continuation forms and functional transfer |
| `EconCSLib.GameTheory.GameForm.Continuation.Iso` | Canonical | Invertible continuation semantics |
| `EconCSLib.GameTheory.GameForm.Continuation.Simulation` | Canonical | Relational-root continuation simulation |
| `EconCSLib.GameTheory.GameForm.Distribution` | Canonical | Distributional realization and Nash transfer under deviation coverage |
| `EconCSLib.GameTheory.GameForm.IndexedContinuation` | Canonical | Arbitrary-index continuation adapter |
| `EconCSLib.GameTheory.GameForm.Law` | Canonical | Law-valued game forms and exact realization |
| `EconCSLib.Math.DependentFiber` | Canonical | Equivalences for dependent action fibers |
| `EconCSLib.Math.Probability.Effective` | Canonical | Governed measure-free aggregate for effective coded-event probability queries |
| `EconCSLib.Math.Probability.Effective.Analytic` | Canonical | Opt-in aggregate for measure, kernel, and integral correctness of effective probability queries |
| `EconCSLib.Math.Probability.Effective.Core` | Internal | Coded events, finite rational simple observables, effective laws, pushforwards, bind, and kernel composition |
| `EconCSLib.Math.Probability.Effective.Enclosure` | Internal | Exact rational enclosures and arbitrary-positive-tolerance query oracles |
| `EconCSLib.Math.Probability.Effective.Semantics` | Internal | Proof-only representation relations for effective event, observable, law, map, and kernel operations |
| `EconCSLib.Math.Probability.Effective.Uniform` | Internal | Exact non-atomic unit-interval backend for finite rational interval-union event codes |
| `EconCSLib.Math.Probability.Effective.UniformSemantics` | Internal | Volume and constant-kernel correctness for the unit-interval effective backend |
| `EconCSLib.Math.Probability.FiniteLaw` | Canonical | Governed aggregate for executable exact finite laws |
| `EconCSLib.Math.Probability.FiniteLaw.Conditioning` | Internal | Partial exact conditioning on Boolean events |
| `EconCSLib.Math.Probability.FiniteLaw.Core` | Internal | Sparse rational laws, composition, mass, and expectation |
| `EconCSLib.Math.Probability.FiniteLaw.Coupling` | Internal | Constructive relation-supported exact finite-law couplings |
| `EconCSLib.Math.Probability.FiniteLaw.DeferredSampling` | Internal | Constructive fresh-query deferred-sampling theorem |
| `EconCSLib.Math.Probability.FiniteLaw.Measure` | Internal | Analytic measure and integral theorems for exact finite laws, with no measure-producing data definition |
| `EconCSLib.Math.Probability.FiniteLaw.Product` | Internal | Ordered finite dependent products |
| `EconCSLib.Math.Probability.FiniteMarkovChain` | Internal | Exact finite absorbing-chain execution, full-domain absorption checking, and rational Bellman solving with explicit failure |
| `EconCSLib.Math.Probability.FiniteMarkovChain.Semantics` | Internal | Analytic correctness of the exact chain checker and solver via the original first-hit law, reward integral, and duration integral |
| `EconCSLib.Math.Probability.JointPrefixes` | Internal | Probability laws on sequences determined by joint finite prefixes |
| `EconCSLib.Math.Probability.KernelInvariant` | Internal | Kernel composition under an invariant input measure |
| `EconCSLib.Math.Probability.PMF.ToMeasure` | Internal | PMF/Giry bridge for analytic consumers |
| `EconCSLib.Math.Probability.RationalIntervalUnion` | Internal | Pure exact inclusion-exclusion evaluator for finite rational interval-union descriptions |
| `EconCSLib.Math.Probability.RationalIntervalUnion.Volume` | Internal | Set and unit-interval volume semantics of the rational event evaluator, including probability bounds |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.ContinuationAgreement` | Internal | Comparing stopped payoffs across continuation horizons |
| `EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.PrefixLawCongruence` | Internal | Congruence of finite event-prefix execution |
