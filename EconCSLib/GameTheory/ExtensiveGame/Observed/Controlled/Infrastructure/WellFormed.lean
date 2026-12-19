/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled

/-!
# General payoff-free controlled well-formedness

Represented-information and optional mover-normalization certificates that require neither
finite action/information carriers nor a structural history-length bound.
`Finite` and `Recall` depend on this leaf without acquiring each other's
assumptions or execution infrastructure.

Pure strategies themselves need no availability assumption: their coordinates
are `RepresentedInfo` values and therefore carry a concrete decision witness.
`PureStrategyAvailabilityCertificate` is retained as the stronger assertion
that every raw information value is represented.
-/

@[expose] public section

namespace ExtensiveGame.ControlledObservedGame

variable {N : Type*} {G : ControlledObservedGame N}

/-- Every declared information state is represented by a player decision. -/
def AllDecisionInfoRepresented
    (G : ControlledObservedGame N) : Prop :=
  ∀ (i : N) (information : G.InfoState i),
    Nonempty (G.DecisionInfoWitness i information)

/-- Every player-labelled history has a nonempty legal-action type. -/
def DecisionMoverCoherent
    (G : ControlledObservedGame N) : Prop :=
  ∀ (history : G.base.History) (i : N),
    G.base.mover history.1 = some i →
      Nonempty (G.base.Action history.1)

/-- Optional certificate asserting that every declared raw information value
is represented by a decision.

Pure strategies are already inhabited without this certificate because their
domain is `RepresentedInfo`. The certificate remains useful to APIs that need
to quantify over the full raw `InfoState` carrier. -/
structure PureStrategyAvailabilityCertificate
    (G : ControlledObservedGame N) : Prop where
  /-- Every declared decision-information state has a concrete witness. -/
  allDecisionInfoRepresented : G.AllDecisionInfoRepresented

/-- Optional higher-level certificate for models that need both inhabited pure
profiles and chance-free execution on reachable histories.

The bundle is deliberately narrow: consumers needing only one component
should state that component instead of requiring this certificate. -/
structure ReachablePureStrategyModelCertificate
    (G : ControlledObservedGame N) : Prop
    extends G.PureStrategyAvailabilityCertificate where
  /-- Every reachable nonterminal history has a strategic mover. -/
  noChanceOnHistories : G.base.NoChanceOnHistories

/-- The legacy availability bundle is exactly full raw-information
representation. -/
theorem pureStrategyAvailabilityCertificate_iff
    (G : ControlledObservedGame N) :
    G.PureStrategyAvailabilityCertificate ↔
      G.AllDecisionInfoRepresented := by
  constructor
  · intro certificate
    exact certificate.allDecisionInfoRepresented
  · intro hrepresented
    exact ⟨hrepresented⟩

/-- The reachable pure-model bundle projects to exactly the two independent
predicates it packages. -/
theorem reachablePureStrategyModelCertificate_iff
    (G : ControlledObservedGame N) :
    G.ReachablePureStrategyModelCertificate ↔
      G.AllDecisionInfoRepresented ∧
        G.base.NoChanceOnHistories := by
  constructor
  · intro certificate
    exact
      ⟨certificate.allDecisionInfoRepresented,
        certificate.noChanceOnHistories⟩
  · rintro ⟨hrepresented, hNoChance⟩
    exact ⟨⟨hrepresented⟩, hNoChance⟩

/-- Mover coherence is exactly terminal-mover normalization on complete
histories reachable from `G.base.init`.

This theorem does not normalize every ambient Arena state: `G.base.History`
contains precisely the occurrence-sensitive histories reachable from the
controlled game's initial state. -/
theorem decisionMoverCoherent_iff_terminal_mover_eq_none_on_histories
    (G : ControlledObservedGame N) :
    G.DecisionMoverCoherent ↔
      ∀ history : G.base.History,
        G.base.isTerminal history.1 →
          G.base.mover history.1 = none := by
  constructor
  · intro hcoherent history hterminal
    cases hmover : G.base.mover history.1 with
    | none => rfl
    | some i =>
        have haction := hcoherent history i hmover
        exact ((not_nonempty_iff.mpr hterminal) haction).elim
  · intro hnormalized history i hmover
    classical
    by_contra hnonempty
    have hterminal : G.base.isTerminal history.1 :=
      not_nonempty_iff.mp hnonempty
    have hnone := hnormalized history hterminal
    rw [hmover] at hnone
    simp at hnone

section Normalization

variable (G : ControlledObservedGame N)
    [(state : G.base.State) → Decidable (G.base.isTerminal state)]

/-- Replacing terminal labels by `none` preserves the mover at a live state. -/
theorem liveMover_iff (s : G.base.State) (i : N)
    (live : G.base.toArena.IsDecision s) :
    (if G.base.isTerminal s then none else G.base.mover s) = some i ↔
      G.base.mover s = some i := by
  have ht : ¬ G.base.isTerminal s := fun h =>
    (G.base.toArena.isTerminal_iff_not_isDecision s).mp h live
  rw [ite_eq_right ht]

/-- Clear ignored terminal labels before comparing presentations that use
different conventions. Histories, observations and live decisions stay fixed. -/
def normalizeTerminalMovers : ControlledObservedGame N where
  base := { G.base with
    mover := fun s => if G.base.isTerminal s then none else G.base.mover s }
  InfoState := G.InfoState
  infoAt h i hm hd := G.infoAt h i ((liveMover_iff G h.1 i hd).mp hm) hd
  InfoAction := G.InfoAction
  actionEquiv h i hm hd := G.actionEquiv h i ((liveMover_iff G h.1 i hd).mp hm) hd
  Observation := G.Observation
  PublicObservation := G.PublicObservation
  observe := G.observe
  publicObserve := G.publicObserve
  publicOf := G.publicOf
  observe_public := G.observe_public
  infoObserve := G.infoObserve
  infoAt_observe h i hm hd := G.infoAt_observe h i ((liveMover_iff G h.1 i hd).mp hm) hd

/-- Every player label remaining after normalization indicates a live decision. -/
theorem normalizeTerminalMovers_coherent :
    G.normalizeTerminalMovers.DecisionMoverCoherent := by
  apply (decisionMoverCoherent_iff_terminal_mover_eq_none_on_histories _).mpr
  intro h ht
  exact ite_eq_left ht

/-- The same information coordinates occur before and after normalization. -/
def normalizeRepresentedInfoEquiv (i : N) :
    G.RepresentedInfo i ≃ G.normalizeTerminalMovers.RepresentedInfo i where
  toFun information :=
    ⟨information.1, by
      obtain ⟨w⟩ := information.2
      exact ⟨⟨w.history, (liveMover_iff G _ i w.decision).mpr w.mover,
        w.decision, w.infoAt_eq⟩⟩⟩
  invFun information :=
    ⟨information.1, by
      obtain ⟨w⟩ := information.2
      exact ⟨⟨w.history, (liveMover_iff G _ i w.decision).mp w.mover,
        w.decision, w.infoAt_eq⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Executable reindexing of the same pure plans across terminal normalization. -/
def normalizePureProfileEquiv :
    G.PureProfile ≃ G.normalizeTerminalMovers.PureProfile where
  toFun p i x := p i ((G.normalizeRepresentedInfoEquiv i).symm x)
  invFun p i x := p i (G.normalizeRepresentedInfoEquiv i x)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transported profiles choose precisely the original action at every decision. -/
theorem normalizePureProfileEquiv_actionAt
    (p : G.PureProfile) (h : G.base.History) (i : N)
    (hm : G.base.mover h.1 = some i)
    (hm' : G.normalizeTerminalMovers.base.mover h.1 = some i)
    (hd : G.base.toArena.IsDecision h.1) :
    PureProfile.actionAt G.normalizeTerminalMovers (G.normalizePureProfileEquiv p)
        h i hm' hd = PureProfile.actionAt G p h i hm hd := rfl

end Normalization

/-- A plan on all declared coordinates, including those with no decision witness. -/
abbrev RawPureStrategy (G : ControlledObservedGame N) (i : N) :=
  (information : G.InfoState i) → G.InfoAction i information

/-- A profile on all declared coordinates, as in the original carrier. -/
abbrev RawPureProfile (G : ControlledObservedGame N) :=
  (i : N) → G.RawPureStrategy i

/-- If every coordinate occurs, restriction to represented information is a bijection. -/
def rawPureStrategyEquiv (h : G.AllDecisionInfoRepresented) (i : N) :
    G.RawPureStrategy i ≃ G.PureStrategy i where
  toFun strategy information := strategy information.val
  invFun strategy information := strategy ⟨information, h i information⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace AllDecisionInfoRepresented

/-- Represented information has a legal abstract action. -/
theorem nonempty_infoAction
    (hrepresented : G.AllDecisionInfoRepresented)
    (i : N) (information : G.InfoState i) :
    Nonempty (G.InfoAction i information) := by
  rcases hrepresented i information with ⟨witness⟩
  have habstract :=
    witness.decision.map
      (G.actionEquiv witness.history i witness.mover
        witness.decision).symm
  simpa [witness.infoAt_eq] using habstract

/-- Represented information makes each raw pure-strategy carrier
inhabited. -/
theorem nonempty_pureStrategy
    (hrepresented : G.AllDecisionInfoRepresented)
    (i : N) :
    Nonempty (G.RawPureStrategy i) := by
  classical
  exact
    ⟨fun information =>
      Classical.choice
        (hrepresented.nonempty_infoAction
          i information)⟩

/-- Represented information makes the raw pure-profile carrier
inhabited. -/
theorem nonempty_pureProfile
    (hrepresented : G.AllDecisionInfoRepresented) :
    Nonempty G.RawPureProfile := by
  classical
  exact
    ⟨fun i =>
      Classical.choice
        (hrepresented.nonempty_pureStrategy i)⟩

end AllDecisionInfoRepresented

/-- Complete-information presentations have no junk decision-information
coordinates. -/
theorem completeInformation_allDecisionInfoRepresented
    (base : ControlledGame N) :
    (completeInformation base).AllDecisionInfoRepresented := by
  intro i information
  exact
    ⟨{ history := information.1
       mover := information.2.1
       decision := information.2.2
       infoAt_eq := rfl }⟩

/-- Each pure-strategy carrier is inhabited without a global mover-coherence
or raw-information representation assumption. -/
theorem nonempty_pureStrategy
    (i : N) :
    Nonempty (G.PureStrategy i) := by
  classical
  exact
    ⟨fun information =>
      Classical.choice
        (G.toControlledDecisionGame.representedInfo_nonempty_infoAction
          i information)⟩

/-- The pure-profile carrier is inhabited without extra well-formedness
assumptions. -/
theorem nonempty_pureProfile
    : Nonempty G.PureProfile := by
  classical
  exact
    ⟨fun i =>
      Classical.choice
        (nonempty_pureStrategy i)⟩

end ExtensiveGame.ControlledObservedGame
