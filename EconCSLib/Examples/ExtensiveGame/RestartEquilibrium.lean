/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Examples.ExtensiveGame.MeasurableKernelContinuationNashBoundary
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Restart.Equilibrium

/-!
# Fresh-restart equilibrium transfer at different histories

In the two-decision game the initial root admits the transfer from
continuation Nash to fresh-restart Nash. The same transfer works after two
moves at the good terminal history. At the second decision the stationary
baseline retains its law, but a timed deviation reaches different terminal
histories under the two clocks and prevents transfer for all deviations.
-/

@[expose] public section

open MeasureTheory MeasurableKernelArena ExtensiveGame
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

/-- Stationarity of the baseline suffices for its own continuation law even
at the live off-path decision. It imposes no restriction on deviations. -/
theorem baseline_compatible_at_second :
    assembledBaseline.IsFreshRestartStateCompatibleAt secondHistory := by
  have action (time : ℕ) (events : AnalyticArena.EventPrefix time)
      (live : ¬ base.isTerminal (latestEventState time events).1) :
      assembledBaseline.compiledPolicy.kernel time events =
        Measure.dirac (baselineBundle (latestEventState time events)) := by
    apply assembledBaseline_compiled_kernel_of_player time events live
    cases hm : base.mover (latestEventState time events).1 with
    | none => exact (no_nonterminal_chance time events live hm).elim
    | some => rfl
  suffices assembledBaseline.IsFreshRestartRootedActionKernelCompatibleAt secondHistory from
    this.state
  let start := ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
    (G := observed) secondHistory
  let initial := historyModel.canonicalContinuationPrefix secondHistory
  intro offset fresh rooted
  let spliced := spliceContinuationPrefix start initial offset fresh
  have same : latestEventState (start + offset) spliced = latestEventState offset fresh :=
    latestEventState_spliceContinuationPrefix_eq_of_rooted start initial offset fresh rooted
  by_cases terminal : base.isTerminal (latestEventState offset fresh).1
  · have ht : base.isTerminal (latestEventState (start + offset) spliced).1 := by
      rw [same]
      exact terminal
    exact (assembledBaseline.compiledPolicy.terminal_zero _ _ ht).trans
      (assembledBaseline.compiledPolicy.terminal_zero _ _ terminal).symm
  · have live : ¬ base.isTerminal (latestEventState (start + offset) spliced).1 := by
      rw [same]
      exact terminal
    exact (action _ _ live).trans
      ((congrArg (fun state => Measure.dirac (baselineBundle state)) same).trans
        (action _ _ terminal).symm)

/-- Both clocks yield the same zero payoff for the stationary baseline at
the second decision, where the timed deviation below separates them. -/
theorem baseline_restartUtility_second :
    evaluation.expectedUtility assembledBaseline secondHistory () = 0 :=
  (evaluation.expectedUtility_eq_continuationExpectedUtility_of_compatible
    assembledBaseline secondHistory baseline_compatible_at_second ()).trans
      assembledBaseline_continuationExpectedUtility_second

/-- At depth two the retained history ends at the good terminal. All
deviations have the same absorbing tail, so continuation Nash transfers. -/
theorem baseline_isNashAt_secondGood :
    evaluation.IsNashAt assembly secondGoodHistory baselineProfile := by
  let : MeasurableSingletonClass AnalyticArena.State :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have terminal : observed.base.isTerminal secondGoodHistory.1 := ⟨Empty.elim⟩
  apply (evaluation.isNashAt_iff_isNashAtContinuation_of_compatible
    assembly secondGoodHistory baselineProfile
      (assembly.freshRestartDeviationCompatibleAt_of_terminal baselineProfile terminal)).mpr
  have tail (p : presentation.KernelBehavioralProfile) {root : observed.CompleteHistory}
      (ht : observed.base.isTerminal root.1) :
      p.continuationStatePathMeasure root =
        @Measure.dirac (ℕ → AnalyticArena.State) _ (fun _ => root) := by
    unfold
      ObservedGame.MeasurableKernelPresentation.KernelBehavioralProfile.continuationStatePathMeasure
    rw [EventHistoryActionPolicy.tailStatePathMeasureFromPrefix_of_terminal,
      historyModel.latestEventState_canonicalContinuationPrefix]
    rw [historyModel.latestEventState_canonicalContinuationPrefix]
    exact ht
  intro who strategy
  unfold ObservedGame.MeasurableHistoryModel.BoundedPathUtility.continuationExpectedUtility
  exact le_of_eq (congrArg (fun law => ∫ path, evaluation.utility who path ∂law)
    ((tail _ terminal).trans (tail _ terminal).symm))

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
