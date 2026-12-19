/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Continuation.Observed

/-!
# Root Nash versus absolute-prefix continuation optimality

This finite one-player game has a root action that immediately earns the
maximal payoff and an off-path action that enters a second decision node.
The baseline profile chooses the maximal root action, but chooses the bad
action at the second node. A certified replacement strategy chooses the good
action at the second node only when the absolute clock is retained.

The regression proves:

* the baseline is Nash at the empty initial history, against every admitted
  measurable unilateral deviation;
* at the canonical absolute-prefix continuation from the off-path second
  history, the certified replacement raises expected payoff from zero to one;
* consequently the baseline is not measurable-kernel subgame perfect.

The game has finitely many histories and deterministic transitions. The
counterexample uses one fixed objective on the original absolute path. It
also checks that a payoff fixed at coordinate one cannot be improved by a
deviation at depth one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Examples.MeasurableKernelContinuationNashBoundary

open ExtensiveGame
open MeasurableKernelArena

/-! ## Finite off-path decision game -/

/-- Root, off-path second decision, and two payoff-labelled terminal states.
-/
inductive Node
  | root
  | second
  | terminalBad
  | terminalGood
  deriving DecidableEq

/-- Both decision nodes admit Boolean actions; terminal nodes admit none. -/
def nodeAction : Node → Type
  | .root => Bool
  | .second => Bool
  | .terminalBad => Empty
  | .terminalGood => Empty

/-- At the root, `true` terminates well while `false` enters the off-path
decision. At the second node, the Boolean action selects the terminal payoff.
-/
def nodeNext : (state : Node) → nodeAction state → Node
  | .root, false => .second
  | .root, true => .terminalGood
  | .second, false => .terminalBad
  | .second, true => .terminalGood
  | .terminalBad, action => nomatch action
  | .terminalGood, action => nomatch action

/-- The unique player controls both decision nodes. -/
def nodeMover : Node → Option Unit
  | .root => some ()
  | .second => some ()
  | .terminalBad => none
  | .terminalGood => none

/-- Payoff is one exactly at the good terminal state. -/
def nodePayoff : Node → Unit → ℝ
  | .root, _ => 0
  | .second, _ => 0
  | .terminalBad, _ => 0
  | .terminalGood, _ => 1

/-- Underlying one-player finite extensive game. -/
def base : ExtensiveGame Unit ℝ where
  State := Node
  Action := nodeAction
  next := nodeNext
  init := .root
  mover := nodeMover
  payoff := nodePayoff

/-- Histories from the initial state of the underlying arena. -/
abbrev BaseHistory :=
  base.toArena.HistoryFrom base.init

/-- The discrete measurable space on base histories. -/
local instance baseHistoryMeasurable :
    MeasurableSpace BaseHistory :=
  ⊤

/-- Empty root history. -/
def rootHistory : BaseHistory :=
  Arena.HistoryFrom.nil base.toArena base.init

/-- Off-path history reached by the root action `false`. -/
def secondHistory : BaseHistory :=
  ⟨.second, rootHistory.2.snoc false⟩

/-- Good terminal history reached directly from the root. -/
def rootGoodHistory : BaseHistory :=
  ⟨.terminalGood, rootHistory.2.snoc true⟩

/-- Bad terminal history reached from the second decision. -/
def secondBadHistory : BaseHistory :=
  ⟨.terminalBad, secondHistory.2.snoc false⟩

/-- Good terminal history reached from the second decision. -/
def secondGoodHistory : BaseHistory :=
  ⟨.terminalGood, secondHistory.2.snoc true⟩

/-- A complete history ending at the root is the empty history. -/
theorem eq_rootHistory_of_endpoint_root
    (history : BaseHistory)
    (hroot : history.1 = .root) :
    history = rootHistory := by
  rcases history with ⟨state, path⟩
  cases path with
  | nil => rfl
  | @snoc previous path action =>
      cases previous with
      | root =>
          cases action <;> contradiction
      | second =>
          cases action <;> contradiction
      | terminalBad =>
          exact Empty.elim action
      | terminalGood =>
          exact Empty.elim action

/-- A complete history ending at the second decision is the unique
root-`false` history. -/
theorem eq_secondHistory_of_endpoint_second
    (history : BaseHistory)
    (hsecond : history.1 = .second) :
    history = secondHistory := by
  rcases history with ⟨state, path⟩
  cases path with
  | nil => contradiction
  | @snoc previous path action =>
      cases previous with
      | root =>
          have hprevious :
              (⟨.root, path⟩ : BaseHistory) =
                rootHistory :=
            eq_rootHistory_of_endpoint_root
              ⟨.root, path⟩ rfl
          cases action with
          | false =>
              cases hprevious
              rfl
          | true =>
              contradiction
      | second =>
          cases action <;> contradiction
      | terminalBad =>
          exact Empty.elim action
      | terminalGood =>
          exact Empty.elim action

/-! ## Observed measurable history presentation -/

/-- Perfect-information observation layer retaining the complete base
history. Every complete history is declared a subgame root. -/
def observed : ObservedGame Unit ℝ :=
  ObservedGame.historyInformation base
    (ObservedGame.CompleteInformation.PublicObservationPresentation.trivial
      base)

/-- Explicit all-history continuation-root presentation for this analysis. -/
def observedRoots : observed.RootPresentation where
  IsRoot := fun _history => True
  init_isRoot := trivial

/-- The external presentation exposes every history as a root. -/
example (history : BaseHistory) :
    observedRoots.IsRoot history :=
  trivial

/-- Complete histories retained by the observed presentation. -/
abbrev History := ObservedGame.CompleteHistory observed

/-- Exact discrete measurable model of the finite complete-history system. -/
noncomputable def historyModel :
    observed.MeasurableHistoryModel :=
  ObservedGame.MeasurableHistoryModel.discrete observed

/-- Use the discrete sigma algebra on the finite history type. -/
local instance historyMeasurable : MeasurableSpace History :=
  ⊤

local instance historyMeasurableSingletonClass :
    MeasurableSingletonClass History where
  measurableSet_singleton :=
    fun _ => MeasurableSpace.measurableSet_top

/-- Measurable arena of the supplied history model. -/
noncomputable abbrev AnalyticArena := historyModel.toArena

local instance : MeasurableSingletonClass AnalyticArena.State :=
  historyMeasurableSingletonClass

local instance actionBundleMeasurableSingletonClass :
    MeasurableSingletonClass AnalyticArena.ActionBundle where
  measurableSet_singleton := by
    intro _
    exact MeasurableSpace.measurableSet_top

/-- Common analytic information is the latest complete history. -/
def eventInformation :
    AnalyticArena.EventInformation where
  Information := fun _ => History
  informationMeasurable := fun _ =>
    ⊤
  informationAt := fun time events =>
    (events ⟨time, Finset.mem_Iic.mpr le_rfl⟩).1
  informationAt_measurable := by
    intro time
    exact measurable_latestEventState time

/-- Identity realization on concrete dependent history/action bundles. -/
noncomputable def realizationKernel (time : ℕ) :
    Kernel
      (AnalyticArena.EventPrefix time ×
        AnalyticArena.ActionBundle)
      AnalyticArena.ActionBundle :=
  Kernel.deterministic
    (fun input => input.2)
    measurable_snd

@[simp]
theorem realizationKernel_apply
    (time : ℕ)
    (events : AnalyticArena.EventPrefix time)
    (action : AnalyticArena.ActionBundle) :
    realizationKernel time (events, action) =
      Measure.dirac action := by
  rw [realizationKernel, Kernel.deterministic_apply]

instance realizationKernel_isFinite
    (time : ℕ) :
    IsFiniteKernel (realizationKernel time) :=
  ⟨⟨1, ENNReal.one_lt_top, fun input => by
      rw [realizationKernel_apply]
      simp⟩⟩

instance realizationKernel_isSFinite
    (time : ℕ) :
    IsSFiniteKernel (realizationKernel time) := by
  exact
    ProbabilityTheory.Kernel.IsFiniteKernel.isSFiniteKernel

/-- Concrete action bundles serve directly as abstract actions. -/
noncomputable def realization :
    EventInformation.ActionRealization eventInformation where
  AbstractAction := fun _ => AnalyticArena.ActionBundle
  abstractActionMeasurable := fun _ =>
    historyModel.historyActionMeasurable
  kernel := realizationKernel
  kernel_isSFinite := by
    intro time
    exact realizationKernel_isSFinite time

/-- Measurable presentation with no reachable chance-controlled history. -/
noncomputable def presentation :
    observed.MeasurableKernelPresentation historyModel where
  information := eventInformation
  realization := realization
  playerInformation := fun _ input => input.2
  player_informationAt := by
    intro _ _ i _ _hnonterminal
    cases i
    rfl
  chanceKernel := fun _ => 0
  chanceKernel_isSFinite := by
    intro _
    infer_instance

/-! ## Role classification and profile assembly -/

/-- Terminal complete histories. -/
def terminalInformationSet : Set History :=
  {history | base.isTerminal history.1}

/-- Player-controlled complete histories. -/
def playerInformationSet : Set History :=
  {history | ¬ base.isTerminal history.1}

/-- Decide terminality by inspecting the concrete action fiber. -/
def terminalDecision (node : Node) :
    Decidable (base.isTerminal node) := by
  change Decidable (IsEmpty (nodeAction node))
  cases node with
  | root => exact isFalse (fun h => h.false false)
  | second => exact isFalse (fun h => h.false false)
  | terminalBad => exact isTrue ⟨fun action => nomatch action⟩
  | terminalGood => exact isTrue ⟨fun action => nomatch action⟩

/-- Exact measurable role classification. -/
def roles :
    presentation.InformationRoles where
  playerTagMeasurable := ⊤
  playerTagDecidableEq := inferInstance
  playerTagSingleton_measurable := by
    intro _
    exact MeasurableSpace.measurableSet_top
  terminalInformationSet := fun _ => terminalInformationSet
  terminalInformationDecidable := fun _ information => by
    change Decidable (information ∈ terminalInformationSet)
    letI := terminalDecision information.1
    unfold terminalInformationSet
    infer_instance
  terminalInformationSet_measurable := by
    intro _
    exact MeasurableSpace.measurableSet_top
  playerInformationSet := fun _ => playerInformationSet
  playerInformationDecidable := fun _ information => by
    change Decidable (information ∈ playerInformationSet)
    letI := terminalDecision information.1
    unfold playerInformationSet
    infer_instance
  playerInformationSet_measurable := by
    intro _
    exact MeasurableSpace.measurableSet_top
  playerTag := fun _ _ => some ()
  playerTag_measurable := by
    intro _
    exact measurable_const
  terminal_at := by
    intro _ _ hterminal
    exact hterminal
  player_at := by
    intro _ _ i hnonterminal _
    cases i
    exact ⟨hnonterminal, hnonterminal, rfl⟩
  chance_at := by
    intro time events hnonterminal hmover
    cases hstate : (latestEventState time events).1 with
    | root =>
        change nodeMover _ = none at hmover
        rw [hstate] at hmover
        contradiction
    | second =>
        change nodeMover _ = none at hmover
        rw [hstate] at hmover
        contradiction
    | terminalBad =>
        exact
          (hnonterminal (by
            rw [hstate]
            change IsEmpty Empty
            exact ⟨Empty.elim⟩)).elim
    | terminalGood =>
        exact
          (hnonterminal (by
            rw [hstate]
            change IsEmpty Empty
            exact ⟨Empty.elim⟩)).elim

/-- No represented nonterminal history is chance controlled. -/
theorem no_nonterminal_chance
    (time : ℕ)
    (events : AnalyticArena.EventPrefix time)
    (hnonterminal :
      ¬ base.isTerminal (latestEventState time events).1)
    (hmover :
      base.mover (latestEventState time events).1 = none) :
    False := by
  cases hstate : (latestEventState time events).1 with
  | root =>
      change nodeMover _ = none at hmover
      rw [hstate] at hmover
      contradiction
  | second =>
      change nodeMover _ = none at hmover
      rw [hstate] at hmover
      contradiction
  | terminalBad =>
      exact
        hnonterminal (by
          rw [hstate]
          change IsEmpty Empty
          exact ⟨Empty.elim⟩)
  | terminalGood =>
      exact
        hnonterminal (by
          rw [hstate]
          change IsEmpty Empty
          exact ⟨Empty.elim⟩)

/-- Profile assembly with an unreachable zero chance branch. -/
def assembly :
    presentation.ProfileAssembly where
  toInformationRoles := roles
  chanceAbstractKernel := fun _ => (0 : @Kernel History (Σ h : History, base.Action h.1) ⊤ ⊤)
  chanceAbstractKernel_isSFinite := by
    intro _
    exact inferInstanceAs
      (IsSFiniteKernel (0 : @Kernel History (Σ h : History, base.Action h.1) ⊤ ⊤))
  chance_isProbability := by
    intro time events hnonterminal hmover
    exact
      (no_nonterminal_chance
        time events hnonterminal hmover).elim
  chance_realization_isProbability := by
    intro time events hnonterminal hmover
    exact
      (no_nonterminal_chance
        time events hnonterminal hmover).elim
  chance_realization_legal := by
    intro time events hnonterminal hmover
    exact
      (no_nonterminal_chance
        time events hnonterminal hmover).elim
  chance_realizedKernel := by
    intro time events hnonterminal hmover
    exact
      (no_nonterminal_chance
        time events hnonterminal hmover).elim

/-! ## Baseline and improving strategies -/

/-- Concrete legal bundle at the root. -/
def rootBundle (action : Bool) :
    AnalyticArena.ActionBundle :=
  ⟨rootHistory, action⟩

/-- Concrete legal bundle at the off-path second history. -/
def secondBundle (action : Bool) :
    AnalyticArena.ActionBundle :=
  ⟨secondHistory, action⟩

/-- Baseline choice: `true` at the root and `false` at the second node. -/
def baselineBundle (history : History) :
    AnalyticArena.ActionBundle :=
  match history.1 with
  | .root => rootBundle true
  | .second => secondBundle false
  | .terminalBad => rootBundle true
  | .terminalGood => rootBundle true

/-- Improving replacement: choose `true` at either decision node. -/
def goodBundle (history : History) :
    AnalyticArena.ActionBundle :=
  match history.1 with
  | .root => rootBundle true
  | .second => secondBundle true
  | .terminalBad => rootBundle true
  | .terminalGood => rootBundle true

theorem baselineBundle_mem_actionFiber
    (history : History)
    (hnonterminal : ¬ base.isTerminal history.1) :
    baselineBundle history ∈
      AnalyticArena.actionFiber history := by
  change (baselineBundle history).1 = history
  cases hstate : history.1 with
  | root =>
      have hhistory :
          history = rootHistory :=
        eq_rootHistory_of_endpoint_root history hstate
      subst history
      rfl
  | second =>
      have hhistory :
          history = secondHistory :=
        eq_secondHistory_of_endpoint_second history hstate
      subst history
      rfl
  | terminalBad =>
      exact
        (hnonterminal (by
          rw [hstate]
          change IsEmpty Empty
          exact ⟨Empty.elim⟩)).elim
  | terminalGood =>
      exact
        (hnonterminal (by
          rw [hstate]
          change IsEmpty Empty
          exact ⟨Empty.elim⟩)).elim

theorem goodBundle_mem_actionFiber
    (history : History)
    (hnonterminal : ¬ base.isTerminal history.1) :
    goodBundle history ∈
      AnalyticArena.actionFiber history := by
  change (goodBundle history).1 = history
  cases hstate : history.1 with
  | root =>
      have hhistory :
          history = rootHistory :=
        eq_rootHistory_of_endpoint_root history hstate
      subst history
      rfl
  | second =>
      have hhistory :
          history = secondHistory :=
        eq_secondHistory_of_endpoint_second history hstate
      subst history
      rfl
  | terminalBad =>
      exact
        (hnonterminal (by
          rw [hstate]
          change IsEmpty Empty
          exact ⟨Empty.elim⟩)).elim
  | terminalGood =>
      exact
        (hnonterminal (by
          rw [hstate]
          change IsEmpty Empty
          exact ⟨Empty.elim⟩)).elim

theorem baselineBundle_measurable :
    @Measurable
      History AnalyticArena.ActionBundle
      historyModel.historyMeasurable
      historyModel.historyActionMeasurable
      baselineBundle := by
  change
    @Measurable
      History AnalyticArena.ActionBundle
      ⊤ ⊤ baselineBundle
  exact fun _ _ => MeasurableSpace.measurableSet_top

theorem goodBundle_measurable :
    @Measurable
      History AnalyticArena.ActionBundle
      historyModel.historyMeasurable
      historyModel.historyActionMeasurable
      goodBundle := by
  change
    @Measurable
      History AnalyticArena.ActionBundle
      ⊤ ⊤ goodBundle
  exact fun _ _ => MeasurableSpace.measurableSet_top

/-- Joint baseline player profile. -/
noncomputable def baselineProfile :
    assembly.PlayerKernelProfile where
  kernel := fun _ =>
    Kernel.deterministic
      (fun input =>
        baselineBundle input.information)
      (baselineBundle_measurable.comp
        (assembly.playerInput_information_measurable _))
  kernel_isSFinite := by
    intro _
    refine @Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ _ ?_
    refine @IsZeroOrMarkovKernel.isFiniteKernel _ _ _ _ _ ?_
    exact ⟨Or.inr (@Kernel.isMarkovKernel_deterministic _ _ _ _ _ _)⟩
  isProbability := by
    intro time events i _ _
    cases i
    erw [Kernel.deterministic_apply]
    exact Measure.dirac.isProbabilityMeasure
  realization_isProbability := by
    intro time events i _ _
    cases i
    change
      ∀ᵐ action
          ∂Measure.dirac
            (baselineBundle
              (latestEventState time events)),
        IsProbabilityMeasure
          (realizationKernel time (events, action))
    exact Filter.Eventually.of_forall fun action => by
      rw [realizationKernel_apply]
      infer_instance
  realization_legal := by
    intro time events i hnonterminal _
    cases i
    change
      ∀ᵐ stateAction
          ∂(Measure.dirac
              (baselineBundle
                (latestEventState time events))).bind
            (Kernel.sectR
              (realizationKernel time) events),
        stateAction ∈
          AnalyticArena.actionFiber
            (latestEventState time events)
    apply
      EventInformation.RealizedActionPolicy.ae_bind_mem_actionFiber_of_ae_mass_one
        (Measure.dirac
          (baselineBundle
            (latestEventState time events)))
        (Kernel.sectR (realizationKernel time) events)
        (latestEventState time events)
    · exact Filter.Eventually.of_forall fun action => by
        rw [Kernel.sectR_apply, realizationKernel_apply]
        infer_instance
    · simpa only [
        ae_dirac_eq,
        Filter.eventually_pure,
        Kernel.sectR_apply,
        realizationKernel_apply] using
          Measure.dirac_apply_of_mem
            (baselineBundle_mem_actionFiber
              (latestEventState time events)
              hnonterminal)

@[simp]
theorem baselineProfile_kernel
    (time : ℕ)
    (input : assembly.PlayerInput time) :
    baselineProfile.kernel time input =
      Measure.dirac
        (baselineBundle input.information) := by
  exact Kernel.deterministic_apply (baselineBundle_measurable.comp
    (assembly.playerInput_information_measurable time)) input

/-- At time zero the replacement uses the baseline move. At positive times
it chooses the good move. Restarting at the second decision changes play. -/
def timedBundle (time : ℕ) (history : History) : AnalyticArena.ActionBundle :=
  if time = 0 then baselineBundle history else goodBundle history

theorem timedBundle_measurable (time : ℕ) : Measurable (timedBundle time) := by
  cases time
  · exact baselineBundle_measurable
  · exact goodBundle_measurable

theorem timedBundle_mem_actionFiber (time : ℕ) (history : History)
    (hnonterminal : ¬ base.isTerminal history.1) :
    timedBundle time history ∈ AnalyticArena.actionFiber history := by
  cases time
  · exact baselineBundle_mem_actionFiber history hnonterminal
  · exact goodBundle_mem_actionFiber history hnonterminal

/-- The replacement uses the absolute event clock to distinguish the
continuation from a fresh restart. -/
noncomputable def goodStrategy :
    assembly.PlayerStrategy () where
  kernel := fun time =>
    Kernel.deterministic (timedBundle time)
      (timedBundle_measurable time)
  kernel_isSFinite := by
    intro _
    refine @Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ _ ?_
    refine @IsZeroOrMarkovKernel.isFiniteKernel _ _ _ _ _ ?_
    exact ⟨Or.inr (@Kernel.isMarkovKernel_deterministic _ _ _ _ _ _)⟩
  isProbability := by
    intro time events _ _
    erw [Kernel.deterministic_apply]
    exact Measure.dirac.isProbabilityMeasure
  realization_isProbability := by
    intro time events _ _
    change
      ∀ᵐ action
          ∂Measure.dirac
            (timedBundle time
              (latestEventState time events)),
        IsProbabilityMeasure
          (realizationKernel time (events, action))
    exact Filter.Eventually.of_forall fun action => by
      rw [realizationKernel_apply]
      infer_instance
  realization_legal := by
    intro time events hnonterminal _
    change
      ∀ᵐ stateAction
          ∂(Measure.dirac
              (timedBundle time
                (latestEventState time events))).bind
            (Kernel.sectR
              (realizationKernel time) events),
        stateAction ∈
          AnalyticArena.actionFiber
            (latestEventState time events)
    apply
      EventInformation.RealizedActionPolicy.ae_bind_mem_actionFiber_of_ae_mass_one
        (Measure.dirac
          (timedBundle time
            (latestEventState time events)))
        (Kernel.sectR (realizationKernel time) events)
        (latestEventState time events)
    · exact Filter.Eventually.of_forall fun action => by
        rw [Kernel.sectR_apply, realizationKernel_apply]
        infer_instance
    · simpa only [
        ae_dirac_eq,
        Filter.eventually_pure,
        Kernel.sectR_apply,
        realizationKernel_apply] using
          Measure.dirac_apply_of_mem
            (timedBundle_mem_actionFiber time
              (latestEventState time events)
              hnonterminal)

@[simp]
theorem goodStrategy_kernel
    (time : ℕ)
    (history : History) :
    goodStrategy.kernel time history =
      Measure.dirac (timedBundle time history) := by
  exact Kernel.deterministic_apply (timedBundle_measurable time) history

/-- Constructive unilateral replacement by the good strategy. -/
noncomputable def deviatedProfile :
    assembly.PlayerKernelProfile :=
  ObservedGame.MeasurableKernelPresentation.ProfileAssembly.PlayerKernelProfile.deviate
    (assembly := assembly)
    baselineProfile () goodStrategy

/-- Assembled baseline kernel profile. -/
noncomputable def assembledBaseline :
    presentation.KernelBehavioralProfile :=
  assembly.toKernelBehavioralProfile baselineProfile

/-- Assembled unilateral deviation. -/
noncomputable def assembledDeviation :
    presentation.KernelBehavioralProfile :=
  assembly.toKernelBehavioralProfile deviatedProfile

/-! ## Exact compiled laws -/

/-- The assembled baseline realizes its selected concrete bundle exactly at
every represented player prefix. -/
theorem assembledBaseline_compiled_kernel_of_player
    (time : ℕ)
    (events : AnalyticArena.EventPrefix time)
    (hnonterminal :
      ¬ base.isTerminal
        (latestEventState time events).1)
    (hmover :
      base.mover
          (latestEventState time events).1 =
        some ()) :
    assembledBaseline.compiledPolicy.kernel time events =
      Measure.dirac
        (baselineBundle
          (latestEventState time events)) := by
  rw [
    ObservedGame.MeasurableKernelPresentation.KernelBehavioralProfile.compiledPolicy_kernel,
    EventInformation.RealizedActionPolicy.realizedKernel_apply]
  change
    (assembly.abstractKernel baselineProfile time
        (latestEventState time events)).bind
        (fun action =>
          realizationKernel time (events, action)) =
      Measure.dirac
        (baselineBundle
          (latestEventState time events))
  have habstract :=
    assembly.abstractKernel_apply_player
      baselineProfile time events ()
      hnonterminal hmover
  change
    assembly.abstractKernel baselineProfile time
        (latestEventState time events) =
      baselineProfile.kernel time
        ⟨some (), latestEventState time events⟩
    at habstract
  rw [habstract, baselineProfile_kernel]
  change
    (realizationKernel time).sectR events ∘ₘ
        Measure.dirac
          (baselineBundle
            (latestEventState time events)) =
      Measure.dirac
        (baselineBundle
          (latestEventState time events))
  rw [
    Measure.dirac_bind
      ((realizationKernel time).sectR events).measurable]
  exact
    realizationKernel_apply time events
      (baselineBundle
        (latestEventState time events))

/-- The assembled replacement realizes its timed bundle exactly at every
represented player prefix. -/
theorem assembledDeviation_compiled_kernel_of_player
    (time : ℕ)
    (events : AnalyticArena.EventPrefix time)
    (hnonterminal :
      ¬ base.isTerminal
        (latestEventState time events).1)
    (hmover :
      base.mover
          (latestEventState time events).1 =
        some ()) :
    assembledDeviation.compiledPolicy.kernel time events =
      Measure.dirac
        (timedBundle time
          (latestEventState time events)) := by
  rw [
    ObservedGame.MeasurableKernelPresentation.KernelBehavioralProfile.compiledPolicy_kernel,
    EventInformation.RealizedActionPolicy.realizedKernel_apply]
  change
    (assembly.abstractKernel deviatedProfile time
        (latestEventState time events)).bind
        (fun action =>
          realizationKernel time (events, action)) =
      Measure.dirac
        (timedBundle time
          (latestEventState time events))
  have habstract :=
    assembly.abstractKernel_apply_player
      deviatedProfile time events ()
      hnonterminal hmover
  change
    assembly.abstractKernel deviatedProfile time
        (latestEventState time events) =
      deviatedProfile.kernel time
        ⟨some (), latestEventState time events⟩
    at habstract
  rw [habstract]
  unfold deviatedProfile
  erw [
    baselineProfile.deviate_kernel_same,
    goodStrategy_kernel]
  change
    (realizationKernel time).sectR events ∘ₘ
        Measure.dirac
          (timedBundle time
            (latestEventState time events)) =
      Measure.dirac
        (timedBundle time
          (latestEventState time events))
  rw [
    Measure.dirac_bind
      ((realizationKernel time).sectR events).measurable]
  exact
    realizationKernel_apply time events
      (timedBundle time
        (latestEventState time events))

/-- The canonical second-history prefix is nonterminal. -/
theorem secondContinuation_nonterminal :
    ¬ base.isTerminal
      (latestEventState
        (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
          (G := observed)
          secondHistory)
        (historyModel.canonicalContinuationPrefix
          secondHistory)).1 := by
  erw [
    historyModel.latestEventState_canonicalContinuationPrefix]
  change ¬ IsEmpty Bool
  intro hempty
  exact hempty.false false

/-- The canonical second-history prefix is controlled by the unique player.
-/
theorem secondContinuation_mover :
    base.mover
        (latestEventState
          (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
            (G := observed)
            secondHistory)
          (historyModel.canonicalContinuationPrefix
            secondHistory)).1 =
      some () := by
  erw [
    historyModel.latestEventState_canonicalContinuationPrefix]
  rfl

/-- The baseline selects `false` on the complete canonical off-path prefix at
absolute time one. -/
theorem assembledBaseline_compiled_kernel_secondContinuation :
    assembledBaseline.compiledPolicy.kernel
        (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
          (G := observed)
          secondHistory)
        (historyModel.canonicalContinuationPrefix
          secondHistory) =
      Measure.dirac (secondBundle false) := by
  erw [
    assembledBaseline_compiled_kernel_of_player
      (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
        (G := observed)
        secondHistory)
      (historyModel.canonicalContinuationPrefix
        secondHistory)
      secondContinuation_nonterminal
      secondContinuation_mover,
    historyModel.latestEventState_canonicalContinuationPrefix]
  rfl

/-- The replacement selects `true` on the same complete canonical off-path
prefix. -/
theorem assembledDeviation_compiled_kernel_secondContinuation :
    assembledDeviation.compiledPolicy.kernel
        (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
          (G := observed)
          secondHistory)
        (historyModel.canonicalContinuationPrefix
          secondHistory) =
      Measure.dirac (secondBundle true) := by
  erw [
    assembledDeviation_compiled_kernel_of_player
      (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
        (G := observed)
        secondHistory)
      (historyModel.canonicalContinuationPrefix
        secondHistory)
      secondContinuation_nonterminal
      secondContinuation_mover,
    historyModel.latestEventState_canonicalContinuationPrefix]
  rfl

/-! ## Exact continuation coordinate laws -/

@[simp]
theorem transition_root_true :
    AnalyticArena.transition (rootBundle true) =
      Measure.dirac rootGoodHistory := by
  change
    AnalyticArena.nextMeasure rootHistory true =
      Measure.dirac rootGoodHistory
  erw [ObservedGame.MeasurableHistoryModel.toArena_nextMeasure]
  rfl

@[simp]
theorem transition_second_false :
    AnalyticArena.transition (secondBundle false) =
      Measure.dirac secondBadHistory := by
  change
    AnalyticArena.nextMeasure secondHistory false =
      Measure.dirac secondBadHistory
  erw [ObservedGame.MeasurableHistoryModel.toArena_nextMeasure]
  rfl

@[simp]
theorem transition_second_true :
    AnalyticArena.transition (secondBundle true) =
      Measure.dirac secondGoodHistory := by
  change
    AnalyticArena.nextMeasure secondHistory true =
      Measure.dirac secondGoodHistory
  erw [ObservedGame.MeasurableHistoryModel.toArena_nextMeasure]
  rfl

/-- The baseline's first future state from the initial history is the good
terminal history. -/
theorem assembledBaseline_continuationCoordinate_one_root :
    (assembledBaseline.continuationStatePathMeasure
        rootHistory).map
        (fun path => path 1) =
      Measure.dirac rootGoodHistory := by
  rw [
    assembledBaseline.continuationStatePathMeasure_coordinate_one_of_nonterminal
      rootHistory]
  · have hkernel :=
      assembledBaseline_compiled_kernel_of_player
        (ObservedGame.MeasurableHistoryModel.canonicalContinuationStart
          (G := observed)
          rootHistory)
        (historyModel.canonicalContinuationPrefix
          rootHistory)
        (by
          erw [
            historyModel.latestEventState_canonicalContinuationPrefix]
          change ¬ IsEmpty Bool
          intro hempty
          exact hempty.false false)
        (by
          erw [
            historyModel.latestEventState_canonicalContinuationPrefix]
          rfl)
    rw [hkernel]
    erw [historyModel.latestEventState_canonicalContinuationPrefix]
    change
      AnalyticArena.transition ∘ₘ
          Measure.dirac (rootBundle true) =
        Measure.dirac rootGoodHistory
    rw [Measure.dirac_bind AnalyticArena.transition.measurable]
    exact transition_root_true
  · change ¬ IsEmpty Bool
    intro hempty
    exact hempty.false false

/-- The off-path second history has probability zero at future coordinate one
under the baseline initial continuation. -/
theorem assembledBaseline_secondHistory_probability_zero :
    ((assembledBaseline.continuationStatePathMeasure
        rootHistory).map
        (fun path => path 1))
        ({secondHistory} : Set History) =
      0 := by
  rw [
    assembledBaseline_continuationCoordinate_one_root]
  have hne :
      rootGoodHistory ≠ secondHistory := by
    intro hequal
    have hendpoint := congrArg Sigma.fst hequal
    exact Node.noConfusion hendpoint
  apply
    (dirac_eq_zero_iff_notMem
      (measurableSet_singleton secondHistory)).2
  simpa only [Set.mem_singleton_iff] using hne

/-- The baseline's first future state from the canonical off-path
continuation is the bad terminal history. -/
theorem assembledBaseline_continuationCoordinate_one_second :
    (assembledBaseline.continuationStatePathMeasure
        secondHistory).map
        (fun path => path 1) =
      Measure.dirac secondBadHistory := by
  rw [
    assembledBaseline.continuationStatePathMeasure_coordinate_one_of_nonterminal
      secondHistory]
  · rw [
      assembledBaseline_compiled_kernel_secondContinuation]
    rw [Measure.dirac_bind AnalyticArena.transition.measurable]
    exact transition_second_false
  · change ¬ IsEmpty Bool
    intro hempty
    exact hempty.false false

/-- The replacement's first future state from the same canonical off-path
continuation is the good terminal history. -/
theorem assembledDeviation_continuationCoordinate_one_second :
    (assembledDeviation.continuationStatePathMeasure
        secondHistory).map
        (fun path => path 1) =
      Measure.dirac secondGoodHistory := by
  rw [
    assembledDeviation.continuationStatePathMeasure_coordinate_one_of_nonterminal
      secondHistory]
  · rw [
      assembledDeviation_compiled_kernel_secondContinuation]
    rw [Measure.dirac_bind AnalyticArena.transition.measurable]
    exact transition_second_true
  · change ¬ IsEmpty Bool
    intro hempty
    exact hempty.false false

/-- With the same retained second history, restarting the clock selects the
bad action. The absolute continuation above selects the good one. -/
theorem assembledDeviation_restartCoordinate_one_second :
    (assembledDeviation.freshRestartStatePathMeasure secondHistory).map
      (fun path => path 1) = Measure.dirac secondBadHistory := by
  change assembledDeviation.compiledPolicy.stateCoordinateMeasure
    historyModel.toArena_terminalSet_measurable secondHistory 1 = _
  erw [EventHistoryActionPolicy.stateCoordinateMeasure_one_of_nonterminal]
  · erw [assembledDeviation_compiled_kernel_of_player]
    · change AnalyticArena.transition ∘ₘ Measure.dirac (secondBundle false) =
        Measure.dirac secondBadHistory
      rw [Measure.dirac_bind AnalyticArena.transition.measurable]
      exact transition_second_false
    · exact fun h => h.false false
    · rfl
  · exact fun h => h.false false

/-! ## Bounded payoff and strict equilibrium refinement -/

/-- Coordinate-one base payoff as a bounded measurable path utility. -/
def evaluation :
    ObservedGame.MeasurableHistoryModel.BoundedPathUtility
      historyModel where
  utility := fun _ path =>
    base.payoff (path 1).1 ()
  utility_measurable := by
    intro _
    have hpayoff :
        @Measurable
          History ℝ
          historyModel.historyMeasurable
          inferInstance
          (fun history =>
            base.payoff history.1 ()) := by
      change
        @Measurable History ℝ ⊤ inferInstance
          (fun history =>
            base.payoff history.1 ())
      exact Measurable.of_discrete
    exact hpayoff.comp (measurable_pi_apply 1)
  bound := 1
  norm_utility_le := by
    intro i path
    cases i
    change
      ‖nodePayoff (path 1).1 ()‖ ≤ (1 : ℝ)
    cases (path 1).1 <;> simp [nodePayoff]

/-- Continuation expected utility is the payoff integral against future state
coordinate one. -/
theorem continuationExpectedUtility_eq_integral_coordinate_one
    (profile : presentation.KernelBehavioralProfile)
    (root : History) :
    evaluation.continuationExpectedUtility
        profile root () =
      ∫ history,
        base.payoff history.1 ()
        ∂(profile.continuationStatePathMeasure root).map
          (fun path => path 1) := by
  unfold
    ObservedGame.MeasurableHistoryModel.BoundedPathUtility.continuationExpectedUtility
    evaluation
  symm
  exact
    integral_map
      (measurable_pi_apply 1).aemeasurable
      (by
        have hpayoff :
            @Measurable
              History ℝ
              historyModel.historyMeasurable
              inferInstance
              (fun history =>
                base.payoff history.1 ()) := by
          change
            @Measurable History ℝ ⊤ inferInstance
              (fun history =>
                base.payoff history.1 ())
          exact Measurable.of_discrete
        exact hpayoff.aestronglyMeasurable)

/-- The baseline earns the maximal payoff at the initial continuation. -/
theorem assembledBaseline_continuationExpectedUtility_root :
    evaluation.continuationExpectedUtility
        assembledBaseline rootHistory () =
      1 := by
  erw [
    continuationExpectedUtility_eq_integral_coordinate_one,
    assembledBaseline_continuationCoordinate_one_root]
  calc
    (∫ history,
      base.payoff history.1 ()
      ∂Measure.dirac rootGoodHistory) =
        base.payoff rootGoodHistory.1 () := by
      exact
        @integral_dirac
          History ℝ _ _ _
          historyModel.historyMeasurable
          historyMeasurableSingletonClass
          (fun history =>
            base.payoff history.1 ())
          rootGoodHistory
    _ = 1 := rfl

/-- The baseline earns zero in the off-path absolute-prefix continuation. -/
theorem assembledBaseline_continuationExpectedUtility_second :
    evaluation.continuationExpectedUtility
        assembledBaseline secondHistory () =
      0 := by
  erw [
    continuationExpectedUtility_eq_integral_coordinate_one,
    assembledBaseline_continuationCoordinate_one_second]
  calc
    (∫ history,
      base.payoff history.1 ()
      ∂Measure.dirac secondBadHistory) =
        base.payoff secondBadHistory.1 () := by
      exact
        @integral_dirac
          History ℝ _ _ _
          historyModel.historyMeasurable
          historyMeasurableSingletonClass
          (fun history =>
            base.payoff history.1 ())
          secondBadHistory
    _ = 0 := rfl

/-- The certified replacement earns one in that same off-path continuation.
-/
theorem assembledDeviation_continuationExpectedUtility_second :
    evaluation.continuationExpectedUtility
        assembledDeviation secondHistory () =
      1 := by
  erw [
    continuationExpectedUtility_eq_integral_coordinate_one,
    assembledDeviation_continuationCoordinate_one_second]
  calc
    (∫ history,
      base.payoff history.1 ()
      ∂Measure.dirac secondGoodHistory) =
        base.payoff secondGoodHistory.1 () := by
      exact
        @integral_dirac
          History ℝ _ _ _
          historyModel.historyMeasurable
          historyMeasurableSingletonClass
          (fun history =>
            base.payoff history.1 ())
          secondGoodHistory
    _ = 1 := rfl

/-- The baseline is Nash at the initial history against every certified
measurable unilateral deviation: it already attains the uniform payoff bound.
-/
theorem baseline_isNashAtContinuation_root :
    evaluation.IsNashAtContinuation
        assembly rootHistory baselineProfile := by
  apply
    evaluation.isNashAtContinuation_of_expectedUtility_eq_bound
      assembly rootHistory baselineProfile
  intro who
  cases who
  change
    evaluation.continuationExpectedUtility
        assembledBaseline rootHistory () =
      (evaluation.bound : ℝ)
  rw [
    assembledBaseline_continuationExpectedUtility_root]
  rfl

/-- The baseline is not continuation Nash at the off-path second history. -/
theorem baseline_not_isNashAtContinuation_second :
    ¬ evaluation.IsNashAtContinuation
        assembly secondHistory baselineProfile := by
  intro hnash
  have himprovement := hnash () goodStrategy
  change
    evaluation.continuationExpectedUtility
        assembledDeviation secondHistory () ≤
      evaluation.continuationExpectedUtility
        assembledBaseline secondHistory ()
    at himprovement
  rw [
    assembledDeviation_continuationExpectedUtility_second,
    assembledBaseline_continuationExpectedUtility_second]
    at himprovement
  norm_num at himprovement

/-- Root Nash can fail the rolling coordinate-one test at a designated root. -/
theorem baseline_not_isTailNashOnAllContinuations :
    ¬ evaluation.IsTailNashOnPresentation
        assembly observedRoots baselineProfile := by
  intro hspe
  exact
    baseline_not_isNashAtContinuation_second
      (hspe secondHistory trivial)

/-! ## One fixed objective at every lawful continuation -/

/-- Test whether the first move entered the second decision. -/
def entersSecond (node : Node) : Bool := decide (node = .second)

/-- If the first move enters the second decision, read the payoff after
both moves. Otherwise the first move already determines the payoff. -/
def originalEvaluation :
    ObservedGame.MeasurableHistoryModel.BoundedPathUtility historyModel where
  utility _ path :=
    if entersSecond (path 1).1 then base.payoff (path 2).1 () else base.payoff (path 1).1 ()
  utility_measurable := by
    intro _
    have hpay : Measurable (fun h : History => base.payoff h.1 ()) := Measurable.of_discrete
    have hs : MeasurableSet {h : History | entersSecond h.1} := MeasurableSpace.measurableSet_top
    have hcoord (n : ℕ) : Measurable (fun f : ℕ → History => f n) := measurable_pi_apply n
    exact Measurable.ite (hcoord 1 hs) (hpay.comp (hcoord 2)) (hpay.comp (hcoord 1))
  bound := 1
  norm_utility_le := by
    intro _ path
    have hb (h : History) : ‖base.payoff h.1 ()‖ ≤ (1 : ℝ) := by
      change ‖nodePayoff h.1 ()‖ ≤ _
      cases h.1 <;> simp [nodePayoff]
    split <;> exact hb _

private theorem ae_at_second (profile : presentation.KernelBehavioralProfile) :
    ∀ᵐ path ∂profile.continuationStatePathMeasure secondHistory, path 0 = secondHistory := by
  apply ae_of_ae_map (f := fun path : ℕ → AnalyticArena.State => path 0)
    (measurable_pi_apply 0).aemeasurable
    (p := fun h => h = secondHistory)
  erw [profile.continuationStatePathMeasure_coordinate_zero]
  change ∀ᵐ h : History ∂Measure.dirac secondHistory, h = secondHistory
  exact (ae_dirac_iff (p := fun y : History => y = secondHistory)
    MeasurableSpace.measurableSet_top).2 rfl

/-- An objective fixed at absolute coordinate one has value zero at depth
one under every strategy, including the improving replacement. -/
theorem coordinate_one_fixed (profile : presentation.KernelBehavioralProfile) :
    (evaluation.originalObjectiveAt secondHistory).continuationExpectedUtility
      profile secondHistory () = 0 := by
  unfold ObservedGame.MeasurableHistoryModel.BoundedPathUtility.continuationExpectedUtility
  rw [← integral_zero (G := ℝ) (μ := profile.continuationStatePathMeasure secondHistory)]
  apply integral_congr_ae
  filter_upwards [ae_at_second profile] with path h
  change base.payoff (path 0).1 () = 0
  rw [h]
  rfl

/-- At depth one, the original two-move objective reads the first future
coordinate because the retained first move entered the second decision. -/
theorem originalEvaluation_second (profile : presentation.KernelBehavioralProfile) :
    (originalEvaluation.originalObjectiveAt secondHistory).continuationExpectedUtility
      profile secondHistory () =
      evaluation.continuationExpectedUtility profile secondHistory () := by
  apply integral_congr_ae
  filter_upwards [ae_at_second profile] with path h
  change (if entersSecond (path 0).1 then base.payoff (path 1).1 ()
    else base.payoff (path 0).1 ()) = base.payoff (path 1).1 ()
  rw [h]
  rfl

/-- Under baseline play the first move already obtains the maximal payoff. -/
theorem originalEvaluation_root :
    originalEvaluation.continuationExpectedUtility assembledBaseline rootHistory () = 1 := by
  rw [← assembledBaseline_continuationExpectedUtility_root]
  apply integral_congr_ae
  have hfirst : ∀ᵐ path ∂assembledBaseline.continuationStatePathMeasure rootHistory,
      path 1 = rootGoodHistory := by
    apply ae_of_ae_map (f := fun path : ℕ → AnalyticArena.State => path 1)
      (measurable_pi_apply 1).aemeasurable
      (p := fun h => h = rootGoodHistory)
    rw [assembledBaseline_continuationCoordinate_one_root]
    change ∀ᵐ h : History ∂Measure.dirac rootGoodHistory, h = rootGoodHistory
    exact (ae_dirac_iff (p := fun y : History => y = rootGoodHistory)
      MeasurableSpace.measurableSet_top).2 rfl
  filter_upwards [hfirst] with path h
  change (if entersSecond (path 1).1 then base.payoff (path 2).1 ()
    else base.payoff (path 1).1 ()) = base.payoff (path 1).1 ()
  rw [h]
  rfl

/-- Full history observations give singleton information at the second
decision and prevent a continuation from cutting an information set. -/
theorem secondHistory_lawful : observed.IsLawfulSubgameRoot secondHistory where
  root_information_singleton _ _ _ _ _ _ _ heq := heq.symm
  information_closed current hc _ _ _ other _ _ heq := by
    change current = other at heq
    exact heq ▸ hc

/-- Root Nash and failure of standard SPE for the same original objective. -/
theorem root_nash_and_not_subgamePerfect :
    originalEvaluation.IsNashAtContinuation assembly rootHistory baselineProfile ∧
      ¬ originalEvaluation.IsStandardSubgamePerfect assembly
        (ObservedGame.CompleteSubgameSystem.canonical observed) baselineProfile := by
  constructor
  · apply originalEvaluation.isNashAtContinuation_of_expectedUtility_eq_bound
    rintro ⟨⟩
    exact originalEvaluation_root
  · intro hspe
    have h := hspe secondHistory secondHistory_lawful () goodStrategy
    change (originalEvaluation.originalObjectiveAt secondHistory).continuationExpectedUtility
        assembledDeviation secondHistory () ≤
      (originalEvaluation.originalObjectiveAt secondHistory).continuationExpectedUtility
        assembledBaseline secondHistory () at h
    rw [originalEvaluation_second, originalEvaluation_second,
      assembledDeviation_continuationExpectedUtility_second,
      assembledBaseline_continuationExpectedUtility_second] at h
    norm_num at h

end Examples.MeasurableKernelContinuationNashBoundary
