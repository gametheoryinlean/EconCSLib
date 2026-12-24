/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Behavior
public import EconCSLib.Math.Probability.FiniteLaw.Measure

/-!
# Supplied infinite execution for observed behavioral games

This adapter indexes a caller-supplied complete-history path law by an observed
behavioral profile. The bounded behavioral executor remains `FiniteLaw`-valued,
and finite-marginal agreement is an explicit certificate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped FiniteLaw.MeasureNotation

namespace ExtensiveGame.ObservedChanceGame.BehavioralProfile

variable {N U : Type*} (G : ObservedChanceGame N U)

/-- Project a caller-supplied complete path probability measure for an observed
behavioral profile. -/
def pathLaw
    [MeasurableSpace
      (G.observed.base.toArena.HistoryFrom G.observed.base.init)]
    (profile : G.observed.BehavioralProfile)
    (current :
      G.observed.base.toArena.HistoryFrom G.observed.base.init)
    (supplied : ProbabilityMeasure
      (ℕ → G.observed.base.toArena.HistoryFrom G.observed.base.init)) :
    Measure
      (ℕ →
        G.observed.base.toArena.HistoryFrom G.observed.base.init) :=
  Arena.pathLaw (toHistoryPolicy G profile) current supplied

/-- The supplied behavioral path law starts at the indexed complete history
when its finite-marginal certificate says so. -/
theorem pathLaw_initial
    [(state : G.observed.base.State) →
      Decidable (G.observed.base.isTerminal state)]
    [MeasurableSpace
      (G.observed.base.toArena.HistoryFrom G.observed.base.init)]
    (profile : G.observed.BehavioralProfile)
    (current :
      G.observed.base.toArena.HistoryFrom G.observed.base.init)
    (supplied : ProbabilityMeasure
      (ℕ → G.observed.base.toArena.HistoryFrom G.observed.base.init))
    (finiteMarginal :
      ∀ time,
        (supplied : Measure
          (ℕ → G.observed.base.toArena.HistoryFrom G.observed.base.init)).map
            (fun path => path time) =
          μ[(G.observed.base.toArena.stochasticHistoryLawFrom
              (toHistoryPolicy G profile) current time).atoms]) :
    (pathLaw G profile current supplied).map (fun path => path 0) =
      Measure.dirac current :=
  Arena.pathLaw_initial
    (toHistoryPolicy G profile) current supplied finiteMarginal

/-- Termination of the supplied law alone. Use `CertifiedAETerminates` to
connect this assertion to the profile and initial history. -/
abbrev AETerminates
    [MeasurableSpace
      (G.observed.base.toArena.HistoryFrom G.observed.base.init)]
    (profile : G.observed.BehavioralProfile)
    (current :
      G.observed.base.toArena.HistoryFrom G.observed.base.init)
    (supplied : ProbabilityMeasure
      (ℕ → G.observed.base.toArena.HistoryFrom G.observed.base.init)) : Prop :=
  Arena.AETerminates (toHistoryPolicy G profile) current supplied

section Certified

variable [(state : G.observed.base.State) → Decidable (G.observed.base.isTerminal state)]
  [MeasurableSpace (G.observed.base.toArena.HistoryFrom G.observed.base.init)]

/-- Almost-sure termination with explicit execution coherence. Complete
histories retain the path so far. The law must start at `current`, follow
legal absorbing transitions, and match the profile's finite laws. -/
structure CertifiedAETerminates
    (profile : G.observed.BehavioralProfile)
    (current : G.observed.base.toArena.HistoryFrom G.observed.base.init)
    (supplied : ProbabilityMeasure
      (ℕ → G.observed.base.toArena.HistoryFrom G.observed.base.init)) : Prop where
  /-- Termination can be tested by a measurable event on complete histories. -/
  measurable_terminal : MeasurableSet {h : G.observed.base.toArena.HistoryFrom
    G.observed.base.init | G.observed.base.isTerminal h.1}
  /-- Every bounded marginal agrees with the executable behavioral profile. -/
  marginal : ∀ time,
    (pathLaw G profile current supplied).map (fun path => path time) =
      μ[(G.observed.base.toArena.stochasticHistoryLawFrom
        (toHistoryPolicy G profile) current time).atoms]
  /-- Individual coordinates come from one legal play starting at `current`. -/
  legal : ∀ᵐ path ∂pathLaw G profile current supplied,
    G.observed.base.toArena.IsCompletePlayPathFrom current path
  /-- Almost every such play reaches a terminal history. -/
  terminates : AETerminates G profile current supplied

/-- In a certified execution the probability of a terminal coordinate is
the exact terminal mass computed from the profile at that horizon. -/
theorem CertifiedAETerminates.terminal_mass
    {profile : G.observed.BehavioralProfile}
    {current : G.observed.base.toArena.HistoryFrom G.observed.base.init}
    {supplied : ProbabilityMeasure
      (ℕ → G.observed.base.toArena.HistoryFrom G.observed.base.init)}
    (h : CertifiedAETerminates G profile current supplied) (time : ℕ) :
    pathLaw G profile current supplied {path | G.observed.base.isTerminal (path time).1} =
      ((G.observed.base.toArena.stochasticHistoryLawFrom
        (toHistoryPolicy G profile) current time).eventMass
          (fun history => decide (G.observed.base.isTerminal history.1)) : ENNReal) := by
  have hm := h.measurable_terminal
  refine Eq.trans (Measure.map_apply (μ := pathLaw G profile current supplied)
    (measurable_pi_apply time) hm).symm ?_
  rw [h.marginal]
  have hm' : MeasurableSet {history : G.observed.base.toArena.HistoryFrom G.observed.base.init |
      decide (G.observed.base.isTerminal history.1) = true} := by simpa using hm
  simpa using FiniteLaw.measure_eventMass
    (G.observed.base.toArena.stochasticHistoryLawFrom (toHistoryPolicy G profile) current time)
    (fun history => decide (G.observed.base.isTerminal history.1)) hm'

end Certified

end ExtensiveGame.ObservedChanceGame.BehavioralProfile
