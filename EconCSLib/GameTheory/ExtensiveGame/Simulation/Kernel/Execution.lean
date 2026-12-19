/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelTrajectory
public import EconCSLib.GameTheory.ExtensiveGame.Simulation.Kernel.Arena
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Kernel.Execution — terminal-aware measurable-kernel execution

One-step policy-controlled execution for `MeasurableKernelArena`.

A policy is a measurable kernel into the total dependent action bundle.  It
is a probability measure concentrated on the current state's legal-action
fiber at nonterminal states, and the zero measure at terminal states.  The
resulting state-step kernel absorbs terminal states with a Dirac law and
composes the policy kernel with the arena transition elsewhere.

## Main definitions

* `MeasurableKernelArena.ActionPolicy` — measurable legal action laws with
  explicit terminal behavior.
* `ActionPolicy.actionStepKernel` — action selection followed by transition.
* `ActionPolicy.stepKernel` — normalized terminal-absorbing execution.
* `KernelArena.Policy.toMeasurable` — exact embedding of discrete policies.

## Main results

* `ActionPolicy.stepKernel_isMarkov` — stopped execution is normalized.
* `ActionPolicy.ae_mem_actionFiber` — policy legality holds almost surely.
* `KernelArena.Policy.toMeasurable_stepKernel_apply_nonterminal` — the
  analytic step law exactly recovers the existing finite-law step law, with no
  countability assumption on the action carrier and no public decidability
  assumption on terminality.

This module deliberately stops at one-step execution.  Finite and infinite
analytic trajectory laws require a separate construction and audit. The
discrete embedding is noncomputable and performs its terminal split
classically; it is not an executable terminal classifier.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped FiniteLaw.MeasureNotation

universe uS uA

namespace MeasurableKernelArena

/-- States with no legal action. -/
def terminalSet (A : MeasurableKernelArena) : Set A.State :=
  {state | IsEmpty (A.Action state)}

/-- Bundled legal actions based at a particular state. -/
def actionFiber (A : MeasurableKernelArena) (state : A.State) :
    Set A.ActionBundle :=
  {stateAction | stateAction.1 = state}

theorem measurableSet_actionFiber (A : MeasurableKernelArena)
    [MeasurableSingletonClass A.State] (state : A.State) :
    MeasurableSet (A.actionFiber state) := by
  exact A.stateProjection_measurable
    (measurableSet_singleton state)

/-- A terminal-aware measurable policy.

At terminal states its action measure is zero.  At nonterminal states it is a
probability measure concentrated on the dependent action fiber of the current
state. -/
structure ActionPolicy (A : MeasurableKernelArena) where
  /-- A measurable, possibly killed, kernel into bundled legal actions. -/
  kernel : Kernel A.State A.ActionBundle
  /-- No action mass is produced at terminal states. -/
  terminal_zero :
    ∀ state, IsEmpty (A.Action state) → kernel state = 0
  /-- Action mass is normalized at nonterminal states. -/
  nonterminal_isProbability :
    ∀ state, ¬ IsEmpty (A.Action state) →
      IsProbabilityMeasure (kernel state)
  /-- At nonterminal states, the selected bundled action is based at the
  current state almost surely.

  This is stated directly in the almost-everywhere filter.  The action fiber
  need not be measurable when state singletons are not measurable, so the
  numerically weaker outer-measure equation `kernel state fiber = 1` is not a
  sound legality certificate in the general analytic model. -/
  legal :
    ∀ state, ¬ IsEmpty (A.Action state) →
      ∀ᵐ stateAction ∂kernel state,
        stateAction ∈ A.actionFiber state

namespace ActionPolicy

variable {A : MeasurableKernelArena}

/-- An action kernel detects terminal states by its zero total mass. -/
theorem measurableSet_terminalSet (policy : A.ActionPolicy) :
    MeasurableSet A.terminalSet := by
  have h : A.terminalSet = {s | policy.kernel s Set.univ = 0} := by
    ext s
    change IsEmpty (A.Action s) ↔ policy.kernel s Set.univ = 0
    constructor
    · intro empty
      rw [policy.terminal_zero s empty]
      rfl
    · intro hz
      by_contra live
      let : IsProbabilityMeasure (policy.kernel s) := policy.nonterminal_isProbability s live
      rw [measure_univ] at hz
      exact one_ne_zero hz
  rw [h]
  exact policy.kernel.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)

/-- The policy chooses a legal bundled action almost surely at each
nonterminal state. -/
theorem ae_mem_actionFiber (policy : A.ActionPolicy)
    (state : A.State) (hnonterminal : ¬ IsEmpty (A.Action state)) :
    ∀ᵐ stateAction ∂policy.kernel state,
      stateAction ∈ A.actionFiber state := by
  exact policy.legal state hnonterminal

/-- On state spaces with measurable singletons, genuine almost-sure legality
recovers the familiar measure-one action-fiber equation. -/
theorem legal_mass_one (policy : A.ActionPolicy)
    [MeasurableSingletonClass A.State]
    (state : A.State) (hnonterminal : ¬ IsEmpty (A.Action state)) :
    policy.kernel state (A.actionFiber state) = 1 := by
  let : IsProbabilityMeasure (policy.kernel state) :=
    policy.nonterminal_isProbability state hnonterminal
  have hmeasure :=
    (ae_mem_iff_measure_eq
      (A.measurableSet_actionFiber state).nullMeasurableSet).mp
        (policy.ae_mem_actionFiber state hnonterminal)
  simpa using hmeasure

/-- Compose the policy's legal-action law with the arena transition. -/
noncomputable def actionStepKernel (policy : A.ActionPolicy) :
    Kernel A.State A.State :=
  A.transition ∘ₖ policy.kernel

/-- Before terminal absorption, a single step samples an action and then
applies the transition at that action. -/
theorem actionStepKernel_apply (policy : A.ActionPolicy) (state : A.State) :
    policy.actionStepKernel state = (policy.kernel state).bind A.transition :=
  rfl

/-- Terminal-absorbing one-step execution.

The explicit proof can be supplied by `policy.measurableSet_terminalSet`.
The arena fields alone do not imply measurability of dependent-action emptiness. -/
noncomputable def stepKernel (policy : A.ActionPolicy)
    (hterminal : MeasurableSet A.terminalSet) :
    Kernel A.State A.State := by
  classical
  exact Kernel.piecewise hterminal Kernel.id policy.actionStepKernel

instance stepKernel_isMarkov (policy : A.ActionPolicy)
    (hterminal : MeasurableSet A.terminalSet) :
    IsMarkovKernel (policy.stepKernel hterminal) := by
  classical
  constructor
  intro state
  rw [stepKernel, Kernel.piecewise_apply]
  split_ifs with hstate
  · infer_instance
  · have hnonterminal :
        ¬ IsEmpty (A.Action state) := by
      simpa only [terminalSet, Set.mem_ofPred_eq] using hstate
    change
      IsProbabilityMeasure
        ((policy.kernel state).bind A.transition)
    let : IsProbabilityMeasure (policy.kernel state) :=
      policy.nonterminal_isProbability state hnonterminal
    exact MeasureTheory.isProbabilityMeasure_bind
      A.transition.aemeasurable
      (Filter.Eventually.of_forall fun stateAction => inferInstance)

@[simp]
theorem stepKernel_apply_terminal (policy : A.ActionPolicy)
    (hterminal : MeasurableSet A.terminalSet)
    (state : A.State) (hstate : IsEmpty (A.Action state)) :
    policy.stepKernel hterminal state = Measure.dirac state := by
  classical
  rw [stepKernel, Kernel.piecewise_apply, ite_eq_left]
  · exact Kernel.id_apply state
  · exact hstate

@[simp]
theorem stepKernel_apply_nonterminal (policy : A.ActionPolicy)
    (hterminal : MeasurableSet A.terminalSet)
    (state : A.State) (hstate : ¬ IsEmpty (A.Action state)) :
    policy.stepKernel hterminal state =
      (policy.kernel state).bind A.transition := by
  classical
  rw [stepKernel, Kernel.piecewise_apply, ite_eq_right]
  · exact policy.actionStepKernel_apply state
  · exact hstate

end ActionPolicy

end MeasurableKernelArena

namespace KernelArena

namespace Policy

variable {A : KernelArena}

private lemma finiteLawMeasure_map_ae
    {X Y : Type*} [MeasurableSpace Y]
    (law : FiniteLaw X) (f : X → Y) (predicate : Y → Prop)
    (hmeasurable : MeasurableSet {y | predicate y})
    (holds : ∀ x, predicate (f x)) :
    ∀ᵐ y ∂(law.map f).atoms.foldr
        (fun atom rest =>
          (atom.2 : ENNReal) • Measure.dirac atom.1 + rest)
        0,
      predicate y := by
  rw [FiniteLaw.map_atoms]
  induction law.atoms with
  | nil => simp
  | cons atom atoms ih =>
      rcases atom with ⟨outcome, weight⟩
      simp only [List.map_cons, List.foldr_cons,
        MeasureTheory.ae_add_measure_iff]
      exact
        ⟨Measure.ae_smul_measure
            ((MeasureTheory.ae_dirac_iff hmeasurable).2
              (holds outcome)) _,
          ih⟩

/-- The killed analytic action kernel induced by a discrete policy. -/
noncomputable def toMeasurableKernel
    (policy : A.Policy) :
    @Kernel A.State (Σ state, A.Action state) ⊤ ⊤ := by
  classical
  letI : MeasurableSpace A.State := ⊤
  letI : MeasurableSpace (Σ state, A.Action state) := ⊤
  exact
      { toFun := fun state =>
          (if hterminal : IsEmpty (A.Action state) then
            0
          else
            (FiniteLaw.map
                (fun action =>
                  (⟨state, action⟩ : Σ state, A.Action state))
                (policy state hterminal)).atoms.foldr
              (fun atom rest =>
                (atom.2 : ENNReal) • Measure.dirac atom.1 + rest)
              0)
        measurable' := by
          exact fun _ _ => MeasurableSpace.measurableSet_top }

@[simp]
theorem toMeasurableKernel_apply_terminal
    (policy : A.Policy)
    (state : A.State) (hstate : IsEmpty (A.Action state)) :
    policy.toMeasurableKernel state = 0 := by
  classical
  simp [toMeasurableKernel, hstate]

@[simp]
theorem toMeasurableKernel_apply_nonterminal
    (policy : A.Policy)
    (state : A.State) (hstate : ¬ IsEmpty (A.Action state)) :
    policy.toMeasurableKernel state =
      (FiniteLaw.map
          (fun action =>
            (⟨state, action⟩ : Σ state, A.Action state))
          (policy state hstate)).atoms.foldr
        (fun atom rest =>
          (atom.2 : ENNReal) • @Measure.dirac _ ⊤ atom.1 + rest)
        0 := by
  classical
  simp [toMeasurableKernel, hstate]

private lemma toMeasurableKernel_isProbability
    (policy : A.Policy)
    (state : A.State) (hstate : ¬ IsEmpty (A.Action state)) :
    IsProbabilityMeasure (policy.toMeasurableKernel state) := by
  let : MeasurableSpace (Σ state, A.Action state) := ⊤
  rw [policy.toMeasurableKernel_apply_nonterminal state hstate]
  exact FiniteLaw.measure_isProbability _

private lemma toMeasurableKernel_legal
    (policy : A.Policy)
    (state : A.State) (hstate : ¬ IsEmpty (A.Action state)) :
    ∀ᵐ stateAction ∂policy.toMeasurableKernel state,
      stateAction.1 = state := by
  let : MeasurableSpace (Σ state, A.Action state) := ⊤
  rw [toMeasurableKernel_apply_nonterminal
    policy state hstate]
  exact finiteLawMeasure_map_ae
    (policy state hstate)
    (fun action =>
      (⟨state, action⟩ : Σ state, A.Action state))
    (fun stateAction => stateAction.1 = state)
    MeasurableSpace.measurableSet_top
    (fun _ => rfl)

/-- Embed a discrete terminal-aware policy as an analytic action policy. -/
noncomputable def toMeasurable
    (policy : A.Policy) :
    A.toMeasurable.ActionPolicy := by
  exact
    { kernel := policy.toMeasurableKernel
      terminal_zero := policy.toMeasurableKernel_apply_terminal
      nonterminal_isProbability := by exact toMeasurableKernel_isProbability policy
      legal := by exact toMeasurableKernel_legal policy }

end Policy

/-- Terminal states form a measurable set after the discrete embedding. -/
theorem toMeasurable_measurableSet_terminalSet (A : KernelArena) :
    MeasurableSet A.toMeasurable.terminalSet :=
  MeasurableSpace.measurableSet_top

@[simp]
theorem Policy.toMeasurable_kernel_apply_nonterminal
    {A : KernelArena}
    (policy : A.Policy)
    (state : A.State) (hstate : ¬ IsEmpty (A.Action state)) :
    policy.toMeasurable.kernel state =
      (FiniteLaw.map
          (fun action =>
            (⟨state, action⟩ : Σ state, A.Action state))
          (policy state hstate)).atoms.foldr
        (fun atom rest =>
          (atom.2 : ENNReal) • @Measure.dirac _ ⊤ atom.1 + rest)
        0 := by
  exact policy.toMeasurableKernel_apply_nonterminal state hstate

/-- Analytic one-step execution recovers the finite-law step law exactly at
nonterminal states, without assuming a countable action carrier. -/
theorem Policy.toMeasurable_stepKernel_apply_nonterminal
    {A : KernelArena}
    (policy : A.Policy)
    (state : A.State) (hstate : ¬ IsEmpty (A.Action state)) :
    policy.toMeasurable.stepKernel
        A.toMeasurable_measurableSet_terminalSet state =
      (A.stepLaw policy state hstate).atoms.foldr
        (fun atom rest =>
          (atom.2 : ENNReal) • @Measure.dirac _ ⊤ atom.1 + rest)
        0 := by
  let : MeasurableSpace A.State := ⊤
  let : MeasurableSpace (Σ state, A.Action state) := ⊤
  rw [MeasurableKernelArena.ActionPolicy.stepKernel_apply_nonterminal
    policy.toMeasurable _ state hstate, policy.toMeasurable_kernel_apply_nonterminal state hstate]
  have h := FiniteLaw.measure_bind
    ((policy state hstate).map (Sigma.mk state : A.Action state → Σ s, A.Action s))
    (fun sa => A.next sa.1 sa.2) Measurable.of_discrete
  rw [FiniteLaw.bind_map] at h
  exact h

/-- Before absorption, the action-step kernel of a finite policy has exactly
the executable one-step law on a live state. -/
theorem Policy.toMeasurable_actionStepKernel_eq_measure
    {A : KernelArena} (policy : A.Policy) (state : A.State)
    (live : ¬ IsEmpty (A.Action state)) :
    letI : MeasurableSpace A.State := ⊤
    policy.toMeasurable.actionStepKernel state =
      μ[(A.stepLaw policy state live).atoms] := by
  have h := policy.toMeasurable_stepKernel_apply_nonterminal state live
  exact (MeasurableKernelArena.ActionPolicy.stepKernel_apply_nonterminal
    policy.toMeasurable A.toMeasurable_measurableSet_terminalSet state live).symm.trans h

/-- The embedded analytic execution absorbs a discrete terminal state with
exactly the same Dirac law used by the stopped finite-law execution. -/
theorem Policy.toMeasurable_stepKernel_apply_terminal
    {A : KernelArena}
    (policy : A.Policy)
    (state : A.State) (hstate : IsEmpty (A.Action state)) :
    policy.toMeasurable.stepKernel
        A.toMeasurable_measurableSet_terminalSet state =
      @Measure.dirac A.State ⊤ state :=
  MeasurableKernelArena.ActionPolicy.stepKernel_apply_terminal
    _ _ _ hstate

end KernelArena
