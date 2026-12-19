/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.StatePath
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Chance.KernelBridge

/-!
# Kernel.DiscreteBridge — supplied discrete-to-analytic path-law bridge

The finite discrete executor computes `FiniteLaw` prefixes. A complete path
measure is supplied separately. This module records equality with an analytic
kernel presentation from agreement of joint prefix laws. The compatibility
lemma also accepts a full path-law certificate directly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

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
