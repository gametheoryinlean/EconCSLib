/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.FiniteExecution
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.KernelBridge

/-!
# Kernel.DiscreteBridge — supplied discrete-to-analytic path-law bridge

The finite discrete executor computes `FiniteLaw` prefixes. A complete path
measure is supplied separately. The theorem
`pathLaw_eq_of_executable_jointPrefixes` compares the supplied law to the
analytic trajectory by identifying both with the joint prefix laws of the
executable history kernel. It requires no law-level identity as an input.

A single-time marginal only describes one coordinate. Recovering joint
prefixes from such marginals would require an additional argument using the
legal extension of complete histories.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KernelArena

/-- The measurable embedding of a stationary policy realizes every finite
state history. Terminality agrees on the two sides. -/
theorem Policy.toStateHistoryPolicy_analyticallyRealizedBy
    {A : KernelArena} [(s : A.State) → Decidable (IsEmpty (A.Action s))]
    (policy : A.Policy) :
    policy.toStateHistoryPolicy.AnalyticallyRealizedBy
      policy.toMeasurable.toHistoryActionPolicy := by
  intro time history
  rw [MeasurableKernelArena.ActionPolicy.toHistoryActionPolicy_kernel_apply,
    StateHistoryPolicy.actionLaw?]
  by_cases h : IsEmpty (A.Action (StatePrefix.ofAnalytic history).latest)
  · rw [dite_eq_left h]
    exact policy.toMeasurable.terminal_zero _ h
  · rw [dite_eq_right h]
    exact policy.toMeasurable_kernel_apply_nonterminal _ h

end KernelArena

open scoped FiniteLaw.MeasureNotation

namespace Arena

variable {A : Arena} {start : A.State}

/-- Use the discrete sigma algebra of the history-kernel lift. -/
local instance historyMeasurableSpace :
    MeasurableSpace (A.HistoryFrom start) :=
  ⊤

section Realization

variable (policy : A.StochasticHistoryPolicy start)
  [MeasurableKernelArena.ActionPolicy.PathExecution
    policy.toKernelPolicy.toMeasurable
    (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet]
  (current : A.HistoryFrom start)
  (supplied : ProbabilityMeasure (ℕ → A.HistoryFrom start))

/-- Identify the supplied law with the analytic history process exactly when
their joint prefix laws agree at every horizon. -/
theorem pathLaw_eq_historyKernelArena_toMeasurable_pathMeasure_iff :
    Arena.pathLaw policy current supplied =
      policy.toKernelPolicy.toMeasurable.pathMeasure
        (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet current ↔
      ∀ n, (supplied : Measure (ℕ → A.HistoryFrom start)).map (Preorder.frestrictLe n) =
        (policy.toKernelPolicy.toMeasurable.pathMeasure
          (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet
          current).map (Preorder.frestrictLe n) := by
  have : IsProbabilityMeasure (policy.toKernelPolicy.toMeasurable.pathMeasure
      (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet current) :=
    MeasurableKernelArena.ActionPolicy.pathMeasure_isProbability _ _ _
  exact @MeasurableKernelArena.probabilityMeasure_eq_iff_map_frestrictLe_eq
    (A.HistoryFrom start) _ _ _ supplied.property this

/-- The lift computes emptiness by inspecting the endpoint of the history. -/
local instance decisionOnHistory
    [(s : A.State) → Decidable (A.IsTerminal s)] :
    (h : (A.historyKernelArena start).State) →
      Decidable (IsEmpty ((A.historyKernelArena start).Action h)) :=
  fun h => inferInstanceAs (Decidable (A.IsTerminal h.1))

/-- The supplied law is the analytic trajectory as soon as its finite
prefixes are computed by the executable lifted policy. No countability
assumption on the ambient state or action types is needed. -/
theorem pathLaw_eq_of_executable_jointPrefixes
    [(s : A.State) → Decidable (A.IsTerminal s)]
    (marginals : ∀ n,
      (supplied : Measure (ℕ → A.HistoryFrom start)).map (Preorder.frestrictLe (0 + n)) =
        μ[((policy.toKernelPolicy.toStateHistoryPolicy.prefixLawFrom 0
          (KernelArena.StatePrefix.initial current) n).map fun h => h.toAnalytic).atoms]) :
    Arena.pathLaw policy current supplied =
      policy.toKernelPolicy.toMeasurable.pathMeasure
        (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet current := by
  apply (pathLaw_eq_historyKernelArena_toMeasurable_pathMeasure_iff policy current supplied).mpr
  intro n
  have h := policy.toKernelPolicy.toStateHistoryPolicy.measure_prefixLawFrom_eq_partialTraj
    _ policy.toKernelPolicy.toStateHistoryPolicy_analyticallyRealizedBy
    0 (KernelArena.StatePrefix.initial current) n
  have hp := policy.toKernelPolicy.toMeasurable.prefixMeasure_eq_partialTraj
    (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet current (0 + n)
  unfold MeasurableKernelArena.ActionPolicy.prefixMeasure at hp
  erw [
    MeasurableKernelArena.ActionPolicy.PathExecution.prefix_eq] at hp
  erw [show policy.toKernelPolicy.toMeasurable.toHistoryActionPolicy.pathStepKernel
        (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet =
      policy.toKernelPolicy.toMeasurable.pathStepKernel
        (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet from
        funext (policy.toKernelPolicy.toMeasurable.toHistoryActionPolicy_pathStepKernel _)] at h
  have eq := (marginals n).trans (h.trans hp.symm)
  rw [Nat.zero_add] at eq
  exact eq

/-- This compatibility lemma takes full path equality as a premise.
`pathLaw_eq_historyKernelArena_toMeasurable_pathMeasure_iff` gives
that premise from agreement of all joint prefixes. Agreement of individual
time marginals alone would be insufficient. -/
theorem pathLaw_eq_historyKernelArena_toMeasurable_pathMeasure
    (realizes :
      (supplied : Measure (ℕ → A.HistoryFrom start)) =
        policy.toKernelPolicy.toMeasurable.pathMeasure
          (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet
          current) :
    Arena.pathLaw policy current supplied =
      policy.toKernelPolicy.toMeasurable.pathMeasure
        (A.historyKernelArena start).toMeasurable_measurableSet_terminalSet
        current :=
  realizes

end Realization

end Arena
