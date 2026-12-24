/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Length
public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Infrastructure.WellFormed

/-!
# Payoff-free finite EFG certificates

Structural finite-EFG hypotheses for `ControlledObservedGame`. General
represented-information and mover-normalization certificates live in
`Controlled.Infrastructure.WellFormed`; this leaf adds only the assumptions and
consequences that genuinely require a finite reachable unfolding or a
structural history-length bound. Pure-profile inhabitation is already general
and is therefore not restated under `FiniteEFGHypotheses`.
-/

@[expose] public section

namespace ExtensiveGame.ControlledObservedGame

variable {N : Type*} {G : ControlledObservedGame N}

/-! ## Finite structure -/

/-- Structural certificate for a finite payoff-free observed EFG.

The bound applies to the reachable complete-history unfolding, not to the
ambient compact state type. Chance laws, recall, player finiteness, and
objectives are intentionally separate. -/
structure FiniteEFGHypotheses
    (G : ControlledObservedGame N) where
  /-- Uniform bound on legal action occurrences. -/
  lengthBound : ℕ
  /-- Every legal continuation of that length has terminated. -/
  hasLengthBound :
    G.base.toArena.HasLengthBoundFrom
      G.base.init lengthBound
  /-- Explicit enumeration of each reachable concrete action fiber. -/
  finiteAction :
    ∀ history : G.base.History,
      Fintype (G.base.Action history.1)
  /-- Executable presentation of every represented decision carrier.

  The explicit equivalence fixes a stable coordinate order.  Equality on
  each abstract action fiber is stored as data because finite laws may have
  an infinite ambient outcome type even though their support is finite.  Raw
  `InfoState` values that never occur at a decision remain irrelevant. -/
  finiteDecisionPresentation :
    ∀ i : N,
      (Σ size : ℕ, G.RepresentedInfo i ≃ Fin size) ×
        (∀ information : G.RepresentedInfo i,
          DecidableEq (G.InfoAction i information.1))

/-- Optional runtime order on abstract actions. Concrete action enumerations
alone do not supply this order, as the witness for a represented coordinate
is stored in `Prop`. Every represented coordinate has at least one action. -/
abbrev ActionPresentation (G : ControlledObservedGame N) :=
  (i : N) → (information : G.RepresentedInfo i) →
    Σ n : ℕ, G.InfoAction i information.1 ≃ Fin (n + 1)

/-- Decode one action index per represented decision. -/
def ActionPresentation.pureProfile (P : G.ActionPresentation)
    (table : (i : N) → (information : G.RepresentedInfo i) → Fin ((P i information).1 + 1)) :
    G.PureProfile :=
  fun i information => (P i information).2.symm (table i information)

/-- Index zero supplies a computable initial profile without classical choice. -/
def ActionPresentation.firstProfile (P : G.ActionPresentation) : G.PureProfile :=
  P.pureProfile fun _ _ => 0

namespace FiniteEFGHypotheses

/-- A finite-EFG certificate makes the history unfolding well-founded. -/
theorem isWellFoundedFrom
    (h : G.FiniteEFGHypotheses) :
    G.base.toArena.IsWellFoundedFrom G.base.init :=
  Arena.HasLengthBoundFrom.isWellFoundedFrom
    h.hasLengthBound

/-- Every complete play under a finite-EFG certificate terminates. -/
theorem eventuallyTerminates
    (h : G.FiniteEFGHypotheses)
    (play : G.base.CompletePlay) :
    play.EventuallyTerminates :=
  Arena.HasLengthBoundAt.eventuallyTerminates
    h.hasLengthBound play

end FiniteEFGHypotheses

end ExtensiveGame.ControlledObservedGame
