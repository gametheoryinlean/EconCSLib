/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Examples.ExtensiveGame.MeasurableKernelContinuationNashBoundary
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Equilibrium

/-!
# Fresh-restart equilibrium transfer at the initial history

In the two-decision game the initial root admits the transfer from
continuation Nash to fresh-restart Nash. At the second decision one
deviation reaches different terminal histories under the two clocks,
violating the hypothesis needed to transfer all deviations.
-/

@[expose] public section

open MeasureTheory
open Examples.MeasurableKernelContinuationNashBoundary

namespace Examples.RestartEquilibrium

/-- At the initial root, every admitted deviation retains the same state law. -/
theorem compatible_at_root :
    assembly.FreshRestartDeviationCompatibleOn (fun root => root = rootHistory)
      baselineProfile := by
  rintro _ rfl
  exact assembly.freshRestartDeviationCompatibleAt_init baselineProfile

/-- The existing continuation equilibrium is a fresh-restart equilibrium at the root. -/
theorem baseline_isNashAt_root :
    evaluation.IsNashAt assembly rootHistory baselineProfile :=
  (evaluation.isNashAt_iff_isNashAtContinuation_of_compatible
    assembly rootHistory baselineProfile (compatible_at_root _ rfl)).mpr
      baseline_isNashAtContinuation_root

/-- At the second decision the same deviation chooses bad on the fresh clock
and good on the absolute clock. Thus the all-deviations hypothesis fails. -/
theorem incompatible_at_second :
    ¬ assembly.FreshRestartDeviationCompatibleAt secondHistory baselineProfile := by
  intro compatible
  have law : assembledDeviation.freshRestartStatePathMeasure secondHistory =
      assembledDeviation.continuationStatePathMeasure secondHistory :=
    compatible.2 () goodStrategy
  have coordinate := assembledDeviation_restartCoordinate_one_second
  rw [law, assembledDeviation_continuationCoordinate_one_second] at coordinate
  let : MeasurableSpace BaseHistory := ⊤
  have same : secondGoodHistory = secondBadHistory := dirac_eq_dirac_iff.mp coordinate
  have endpoints : Node.terminalGood = Node.terminalBad := congrArg Sigma.fst same
  contradiction

end Examples.RestartEquilibrium
