/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Presentation.Kernel.Core

/-!
# Analytic-kernel adapter to controlled complete-path semantics

Both adapters use the payoff-free `CompletePathLawSemantics`. The fresh
adapter starts with one event at time zero. The absolute-prefix adapter
requires a joint event prefix ending at the current history. It retains
the original clock for every action and reports future states starting
at offset zero. Their coordinate-one equations expose which policy kernel
each evaluator uses.

Normalization follows from the trajectory construction. Both adapters
require almost-sure legality explicitly. For a coarse measurable history
space, even equality to the initial point may fail to hold almost surely
under its Dirac measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExtensiveGame.ObservedGame.MeasurableKernelPresentation

universe uN uU uStrategy

variable {N : Type uN} {U : Type uU}
  {G : ObservedGame N U}
  {model : MeasurableHistoryModel G}
  {presentation : G.MeasurableKernelPresentation model}

variable (Strategy : N → Type uStrategy)
  (assemble : (∀ i, Strategy i) → presentation.KernelBehavioralProfile)

section FreshRestart

variable (lawful :
  ∀ (profile : ∀ i, Strategy i)
    (current : G.toControlledObservedGame.base.History),
    ∀ᵐ path ∂(assemble profile).statePathMeasure current,
      G.toControlledObservedGame.base.toArena.IsCompletePlayPathFrom current path)

/-- Start a new clock at each supplied history. For time-dependent strategies
use `absolutePrefixKernelBehavioralCompletePathLawSemantics` when evaluating
continuations with the original clock. -/
noncomputable def freshRestartKernelBehavioralCompletePathLawSemantics :
    @ControlledObservedGame.CompletePathLawSemantics
      N G.toControlledObservedGame model.historyMeasurable :=
  letI : MeasurableSpace G.toControlledObservedGame.base.History := model.historyMeasurable
  { Strategy := Strategy
    pathLaw := fun profile current => (assemble profile).statePathMeasure current
    pathLaw_isProbability := fun profile current =>
      MeasurableKernelArena.EventHistoryActionPolicy.statePathMeasure_isProbability
        (assemble profile).compiledPolicy model.toArena_terminalSet_measurable current
    pathLaw_ae_legal := lawful
    boundedCompleteHistoryLaw := fun profile current time =>
      ((assemble profile).statePathMeasure current).map (fun path => path time)
    boundedCompleteHistoryLaw_eq_map := fun _ _ _ => rfl }

/-- The fresh adapter realizes the assembled profile's time-zero state law. -/
theorem freshRestartKernelBehavioralCompletePathLawSemantics_realizesExecution :
    @ControlledObservedGame.CompletePathLawSemantics.RealizesExecution
      N G.toControlledObservedGame model.historyMeasurable
      (freshRestartKernelBehavioralCompletePathLawSemantics Strategy assemble lawful)
      (fun profile current => (assemble profile).statePathMeasure current) :=
  fun _ _ => rfl

/-- A fresh run at a live history always consults the time-zero action kernel. -/
theorem freshRestartKernelBehavioralCompletePathLawSemantics_coordinate_one
    (profile : ∀ i, Strategy i) (current : CompleteHistory G)
    (live : ¬ G.base.isTerminal current.1) :
    letI : MeasurableSpace G.toControlledObservedGame.base.History := model.historyMeasurable
    (freshRestartKernelBehavioralCompletePathLawSemantics
      Strategy assemble lawful).boundedCompleteHistoryLaw profile current 1 =
      model.toArena.transition ∘ₘ
        (assemble profile).compiledPolicy.kernel 0
          (fun _ => model.toArena.initialEvent current) :=
  (assemble profile).compiledPolicy.stateCoordinateMeasure_one_of_nonterminal
    model.toArena_terminalSet_measurable current live

end FreshRestart

section AbsolutePrefix

variable (start : CompleteHistory G → ℕ)
  (initialPrefix : (current : CompleteHistory G) →
    { events : model.toArena.ContinuationPrefix (start current) //
      MeasurableKernelArena.latestEventState (start current) events = current })
  (lawful :
    ∀ (profile : ∀ i, Strategy i) (current : CompleteHistory G),
      ∀ᵐ path ∂(assemble profile).compiledPolicy.tailStatePathMeasureFromPrefix
          model.toArena_terminalSet_measurable (start current) (initialPrefix current).1,
        G.toControlledObservedGame.base.toArena.IsCompletePlayPathFrom current path)

/-- Run the policy from an explicit absolute event prefix at each history.
The returned state path is indexed by elapsed time. The strategy still sees
the original joint prefix, even if it has zero probability under the profile. -/
noncomputable def absolutePrefixKernelBehavioralCompletePathLawSemantics :
    @ControlledObservedGame.CompletePathLawSemantics
      N G.toControlledObservedGame model.historyMeasurable :=
  letI : MeasurableSpace G.toControlledObservedGame.base.History := model.historyMeasurable
  let law := fun profile current =>
    (assemble profile).compiledPolicy.tailStatePathMeasureFromPrefix
      model.toArena_terminalSet_measurable (start current) (initialPrefix current).1
  { Strategy := Strategy
    pathLaw := law
    pathLaw_isProbability := fun profile current =>
      (assemble profile).compiledPolicy.tailStatePathMeasureFromPrefix_isProbability
        model.toArena_terminalSet_measurable (start current) (initialPrefix current).1
    pathLaw_ae_legal := lawful
    boundedCompleteHistoryLaw := fun profile current time =>
      (law profile current).map (fun path => path time)
    boundedCompleteHistoryLaw_eq_map := fun _ _ _ => rfl }

/-- A live continuation consults the policy at the supplied absolute time
and event prefix, including the action that led to the current history. -/
theorem absolutePrefixKernelBehavioralCompletePathLawSemantics_coordinate_one
    (profile : ∀ i, Strategy i) (current : CompleteHistory G)
    (live : ¬ G.base.isTerminal current.1) :
    letI : MeasurableSpace G.toControlledObservedGame.base.History := model.historyMeasurable
    (absolutePrefixKernelBehavioralCompletePathLawSemantics
      Strategy assemble start initialPrefix lawful).boundedCompleteHistoryLaw profile current 1 =
      model.toArena.transition ∘ₘ
        (assemble profile).compiledPolicy.kernel (start current) (initialPrefix current).1 := by
  refine (assemble profile).compiledPolicy
    |>.tailStatePathMeasureFromPrefix_coordinate_one_of_nonterminal
      model.toArena_terminalSet_measurable (start current) (initialPrefix current).1 ?_
  rw [(initialPrefix current).2]
  exact live

end AbsolutePrefix

end ExtensiveGame.ObservedGame.MeasurableKernelPresentation
