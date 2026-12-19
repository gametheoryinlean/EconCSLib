/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Examples.ExtensiveGame.FiniteLawIntegral
public import EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory

/-!
# Finite complete paths under a bounded termination hypothesis

This example executes a finite-support history policy to a supplied
horizon, then replays each resulting complete history and holds its last value.
Coordinates are computed on demand, with the absolute length of the incoming
history retained. No infinite array or equality decision on paths is needed.

The termination hypothesis concerns only positive atoms at the given horizon.
Zero-weight nonterminal atoms may remain in the sparse presentation; no legal
complete play is fabricated for them. Under the hypothesis all positive paths
are legal and absorbing, and every coordinate law agrees with the original
executor, including coordinates beyond the supplied horizon.

Finite path data remain executable. Their weighted Dirac interpretation and
the certificates for the existing supplied-law interface occur downstream in
theorems. This example does not change the general infinite execution API.
-/

@[expose] public section

open MeasureTheory

namespace Examples.ExtensiveGame.FiniteCompletePath

section Replay

variable {A : Arena} {start : A.State}

/-- Read an absolute history prefix, holding the endpoint after exhaustion. -/
def prefixAt : {finish : A.State} → A.History start finish → ℕ → A.HistoryFrom start :=
  Arena.FiniteCompletePath.prefixAt

end Replay

section Execution

variable {A : Arena} {start : A.State}
variable [(state : A.State) → Decidable (A.IsTerminal state)]

/-- Execute to the horizon and replay the stored finite histories on demand.
Only positive atoms are claimed to be complete legal paths under termination.
In particular, a zero-weight unfinished history is never bundled as a play. -/
def completePaths (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ) :
    FiniteLaw (ℕ → A.HistoryFrom start) :=
  Arena.FiniteCompletePath.law policy current horizon

/-- Positive paths start at the actual incoming history, including its actions. -/
theorem completePaths_initial (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (path : ℕ → A.HistoryFrom start)
    (hpath : (completePaths policy current horizon).HasPositiveAtom path) :
    path 0 = current :=
  Arena.FiniteCompletePath.law_initial policy current horizon path hpath

/-- The supplied bound suffices for all natural-number marginals, both before
and after the bound. Sparse representation equality is deliberately not required. -/
theorem completePaths_marginal (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (terminated : ∀ final,
      (A.stochasticHistoryLawFrom policy current horizon).HasPositiveAtom final →
        A.IsTerminal final.1) (n : ℕ) :
    ((completePaths policy current horizon).map (fun path => path n)).Equivalent
      (A.stochasticHistoryLawFrom policy current n) :=
  Arena.FiniteCompletePath.law_marginal policy current horizon terminated n

/-- Every positive path uses only positive-policy actions, and terminal
coordinates absorb. No legality is claimed for a zero-mass branch. -/
theorem completePaths_legalTransition (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (terminated : ∀ final,
      (A.stochasticHistoryLawFrom policy current horizon).HasPositiveAtom final →
        A.IsTerminal final.1)
    (path : ℕ → A.HistoryFrom start)
    (hpath : (completePaths policy current horizon).HasPositiveAtom path) (n : ℕ) :
    Arena.IsLegalAbsorbingTransition policy (path n) (path (n + 1)) :=
  Arena.FiniteCompletePath.law_legalTransition policy current horizon terminated path hpath n

/-- The replay is a canonical complete play. This identifies the algorithm
with `prependHistory` followed by terminal `stutter`, shifted by the actual
incoming history length. -/
theorem completePaths_legal (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (terminated : ∀ final,
      (A.stochasticHistoryLawFrom policy current horizon).HasPositiveAtom final →
        A.IsTerminal final.1)
    (path : ℕ → A.HistoryFrom start)
    (hpath : (completePaths policy current horizon).HasPositiveAtom path) :
    A.IsCompletePlayPathFrom current path :=
  Arena.FiniteCompletePath.law_legal policy current horizon terminated path hpath

/-- Every positive path is terminal at the supplied horizon. -/
theorem completePaths_terminal (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (terminated : ∀ final,
      (A.stochasticHistoryLawFrom policy current horizon).HasPositiveAtom final →
        A.IsTerminal final.1)
    (path : ℕ → A.HistoryFrom start)
    (hpath : (completePaths policy current horizon).HasPositiveAtom path) :
    A.IsTerminal (path horizon).1 :=
  Arena.FiniteCompletePath.law_terminal policy current horizon terminated path hpath

end Execution

open scoped FiniteLaw.MeasureNotation

section MeasureInterpretation

variable {A : Arena} {start : A.State}
variable [(state : A.State) → Decidable (A.IsTerminal state)]
variable [MeasurableSpace (A.HistoryFrom start)]

/-- The actual finite weighted Dirac path measure has the executor's coordinate
measures at every time. Only coordinate projection must be measurable here. -/
theorem measure_finiteMarginal (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (terminated : ∀ final,
      (A.stochasticHistoryLawFrom policy current horizon).HasPositiveAtom final →
        A.IsTerminal final.1) (n : ℕ) :
    (μ[(completePaths policy current horizon).atoms]).map (fun path => path n) =
      μ[(A.stochasticHistoryLawFrom policy current n).atoms] := by
  rw [FiniteLaw.measure_map _ _ (measurable_pi_apply n)]
  exact FiniteLawIntegral.measure_eq_of_equivalent
    (completePaths_marginal policy current horizon terminated n)

variable [MeasurableSingletonClass (A.HistoryFrom start)]

/-- Construct the existing supplied-law interface's probability measure and
all coherence certificates from the finite algorithm. The only termination
input is the positive-atom bound; neither a measure nor realization is assumed.
The measure is explicitly the weighted Dirac interpretation of `completePaths`.
Measurable singletons make arbitrary predicates valid almost surely at atoms. -/
theorem exists_pathLaw (policy : A.StochasticHistoryPolicy start)
    (current : A.HistoryFrom start) (horizon : ℕ)
    (terminated : ∀ final,
      (A.stochasticHistoryLawFrom policy current horizon).HasPositiveAtom final →
        A.IsTerminal final.1) :
    ∃ supplied : ProbabilityMeasure (ℕ → A.HistoryFrom start),
      (supplied : Measure (ℕ → A.HistoryFrom start)) =
          μ[(completePaths policy current horizon).atoms] ∧
      (∀ n, (Arena.pathLaw policy current supplied).map (fun path => path n) =
        μ[(A.stochasticHistoryLawFrom policy current n).atoms]) ∧
      (∀ᵐ path ∂Arena.pathLaw policy current supplied,
        ∀ n, Arena.IsLegalAbsorbingTransition policy (path n) (path (n + 1))) ∧
      (∀ᵐ path ∂Arena.pathLaw policy current supplied,
        A.IsCompletePlayPathFrom current path) ∧
      (∀ᵐ path ∂Arena.pathLaw policy current supplied,
        A.IsTerminal (path horizon).1) ∧
      (∀ᵐ path ∂Arena.pathLaw policy current supplied,
        ∀ n, A.IsTerminal (path n).1 → path (n + 1) = path n) := by
  let law := completePaths policy current horizon
  have := FiniteLawIntegral.isProbabilityMeasure law
  refine ⟨⟨μ[law.atoms], inferInstance⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact measure_finiteMarginal policy current horizon terminated
  · exact FiniteLawIntegral.ae_of_positive law _ (fun path hp =>
      completePaths_legalTransition policy current horizon terminated path hp)
  · exact FiniteLawIntegral.ae_of_positive law _ (fun path hp =>
      completePaths_legal policy current horizon terminated path hp)
  · exact FiniteLawIntegral.ae_of_positive law _ (fun path hp =>
      completePaths_terminal policy current horizon terminated path hp)
  · apply FiniteLawIntegral.ae_of_positive law
    intro path hp n ht
    rcases completePaths_legalTransition policy current horizon terminated path hp n with
      hs | ⟨hn, _⟩
    · exact hs.2
    · exact (hn ht).elim

end MeasureInterpretation

section Regression

/-- A prehistory, a fork, a delayed terminal route, and a zero-probability loop. -/
inductive Node
  | entry | fork | middle | terminal | loop
  deriving DecidableEq, Repr

/-- The loop has legal actions forever; only its chance weight is zero. -/
def arena : Arena where
  State := Node
  Action
    | .entry | .middle | .loop => Unit
    | .fork => Fin 3
    | .terminal => PEmpty
  next
    | .entry, _ => .fork
    | .fork, a => if a = 0 then .terminal else if a = 1 then .middle else .loop
    | .middle, _ => .terminal
    | .loop, _ => .loop
    | .terminal, a => PEmpty.elim a

/-- Decide termination from the current state and its action type. -/
local instance terminalDecidable : (state : arena.State) → Decidable (arena.IsTerminal state)
  | .entry | .middle | .loop => isFalse (fun h => h.false ())
  | .fork => isFalse (fun h => h.false (0 : Fin 3))
  | .terminal => isTrue ⟨PEmpty.elim⟩

/-- Duplicated immediate termination, delayed termination, and a zero loop. -/
def forkLaw : FiniteLaw (Fin 3) where
  atoms := [(0, 1 / 2), (1, 1 / 3), (0, 1 / 6), (2, 0)]
  normalized := by norm_num

/-- Every non-fork nonterminal state has its explicit sole action. -/
def policy : arena.StochasticHistoryPolicy .entry := by
  intro history hn
  rcases history with ⟨state, history⟩
  cases state with
  | entry | middle | loop => exact FiniteLaw.pure ()
  | fork => exact forkLaw
  | terminal => exact (hn ⟨PEmpty.elim⟩).elim

/-- The incoming history already contains one action. -/
def current : arena.HistoryFrom .entry := ⟨.fork, Arena.History.nil.snoc ()⟩

/-- The immediate route reaches the terminal state after one further action. -/
def direct : arena.HistoryFrom .entry := ⟨_, current.2.snoc (0 : Fin 3)⟩

/-- The delayed route reaches the same world endpoint one action later. -/
def delayed : arena.HistoryFrom .entry := ⟨_, (current.2.snoc (1 : Fin 3)).snoc ()⟩

/-- This history has zero weight and is still nonterminal at the chosen bound. -/
def ghost : arena.HistoryFrom .entry := ⟨_, (current.2.snoc (2 : Fin 3)).snoc ()⟩

/-- The executor preserves duplicate and zero atoms in its sparse representation. -/
theorem two_step_atoms :
    (arena.stochasticHistoryLawFrom policy current 2).atoms =
      [(direct, 1 / 2), (delayed, 1 / 3), (direct, 1 / 6), (ghost, 0)] := by
  change [(direct, (1 / 2 : ℚ≥0) * 1), (delayed, (1 / 3 : ℚ≥0) * (1 * 1)),
    (direct, (1 / 6 : ℚ≥0) * 1), (ghost, 0 * (1 * 1))] = _
  norm_num

/-- The bound is proved only on positive atoms: it does not claim the loop terminates. -/
theorem terminated_by_two : ∀ final,
    (arena.stochasticHistoryLawFrom policy current 2).HasPositiveAtom final →
      arena.IsTerminal final.1 := by
  rintro final ⟨weight, hmem, hw⟩
  rw [two_step_atoms] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨PEmpty.elim⟩
  · exact ⟨PEmpty.elim⟩
  · exact ⟨PEmpty.elim⟩
  · exact (hw rfl).elim

/-- The zero-weight loop history is unfinished and cannot be claimed as a play. -/
theorem ghost_unfinished : ¬ arena.IsTerminal ghost.1 := fun h => h.false ()

/-- Holding the unfinished zero atom after the horizon would be illegal.
Its presence is harmless only because every occurrence has weight zero. -/
theorem ghost_replay_not_legal :
    ¬ arena.IsCompletePlayPathFrom current
      (fun n => prefixAt ghost.2 (current.2.length + n)) := by
  intro hp
  have hs := hp.2 2
  change (arena.IsTerminal ghost.1 ∧ ghost = ghost) ∨ arena.IsChildFrom ghost ghost at hs
  rcases hs with ⟨ht, _⟩ | hc
  · exact ghost_unfinished ht
  · have hlength := hc.length_eq
    change 3 = 3 + 1 at hlength
    omega

/-- Two terminal histories share a world endpoint but retain different actions
and different absolute lengths. -/
theorem distinct_histories : direct.1 = delayed.1 ∧ direct ≠ delayed ∧
    direct.2.length = 2 ∧ delayed.2.length = 3 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro h
  have := congrArg (fun history : arena.HistoryFrom .entry => history.2.length) h
  contradiction

/-- Sampling a finite list of coordinates executes without path equality or an
infinite array. The retained zero atom visibly stays in the loop. -/
theorem coordinate_samples :
    ((completePaths policy current 2).map
      (fun path => (List.range 5).map (fun n => path n |>.1))).atoms =
      [([.fork, .terminal, .terminal, .terminal, .terminal], 1 / 2),
       ([.fork, .middle, .terminal, .terminal, .terminal], 1 / 3),
       ([.fork, .terminal, .terminal, .terminal, .terminal], 1 / 6),
       ([.fork, .loop, .loop, .loop, .loop], 0)] := by
  simp only [completePaths, Arena.FiniteCompletePath.law, FiniteLaw.map_atoms,
    two_step_atoms, List.map_map]
  rfl

/-- At the bound and long afterward the same exact expected absolute length
distinguishes the delayed history from the direct one. -/
theorem lengths_after_bound :
    (completePaths policy current 2).expectRat (fun path => (path 2).2.length) = 7 / 3 ∧
    (completePaths policy current 2).expectRat (fun path => (path 100).2.length) = 7 / 3 := by
  decide +kernel

/-- Horizon zero at an already terminal nonempty history constructs its constant path. -/
theorem terminal_at_zero :
    ((completePaths policy direct 0).map
      (fun path => ((path 0).2.length, (path 100).2.length))).atoms = [((2, 2), 1)] := by
  decide +kernel

/-- Use the discrete σ-algebra for the finite-law interpretation. -/
local instance : MeasurableSpace (arena.HistoryFrom .entry) := ⊤

/-- A concrete downstream consumer obtains the complete probability measure,
all coordinate marginals, and legality from the proved bound, without supplying
any path law or realization certificate. -/
theorem regression_pathLaw : ∃ supplied : ProbabilityMeasure (ℕ → arena.HistoryFrom .entry),
    (supplied : Measure (ℕ → arena.HistoryFrom .entry)) =
        μ[(completePaths policy current 2).atoms] ∧
    (∀ n, (Arena.pathLaw policy current supplied).map (fun path => path n) =
      μ[(arena.stochasticHistoryLawFrom policy current n).atoms]) ∧
    (∀ᵐ path ∂Arena.pathLaw policy current supplied,
      arena.IsCompletePlayPathFrom current path) := by
  obtain ⟨law, heq, hmarginal, _, hlegal, _⟩ := exists_pathLaw policy current 2 terminated_by_two
  exact ⟨law, heq, hmarginal, hlegal⟩

end Regression

end Examples.ExtensiveGame.FiniteCompletePath
