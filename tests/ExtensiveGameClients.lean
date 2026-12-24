/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite
import EconCSLib.GameTheory.ExtensiveGame.ImperfectInformation
import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.KernelWeakSimulation
import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.StochasticNaturality
import EconCSLib.GameTheory.ExtensiveGame.StochasticGameTree

/-!
# Clients of the structural, execution and relation layers

Two states encode the same information-set choice with opposite bits.
The next examples exercise history transport and stochastic action
matching. Two more build policy matches through the simulation spelling and
along a relation that is not a simulation's. The final ones evaluate a
positional outcome of a no-chance tree through its stochastic embedding and
state standard equilibrium existence and the structural bridge on it.
-/

namespace ExtensiveGameClients

private def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- One player sees one information set. The state determines the encoding
of the action, which the player cannot observe. -/
private abbrev game : FiniteImperfectGame Unit Unit where
  State := Bool
  InfoSet := Unit
  InfoAction := fun _ => Bool
  Action := fun _ => Bool
  next := fun state _ => !state
  init := false
  mover := fun _ => some ()
  info := fun _ => some ()
  actionEquiv := fun state _ _ => if state then flip else Equiv.refl _
  payoff := fun _ _ => ()

private def choose : game.PureStrategy () := fun _ => true

example : FiniteImperfectGame.PureStrategy.actionAt game choose
    (s := false) (k := ()) rfl rfl (fun h => h.false true) = true := rfl

example : FiniteImperfectGame.PureStrategy.actionAt game choose
    (s := true) (k := ()) rfl rfl (fun h => h.false true) = false := rfl

example (σ : game.PureStrategy ()) :
    FiniteImperfectGame.PureStrategy.actionAt game σ (s := false) (k := ()) rfl rfl (fun h => h.false true) =
      !(FiniteImperfectGame.PureStrategy.actionAt game σ (s := true) (k := ()) rfl rfl (fun h => h.false true)) :=
  game.actionAt_same_info σ (s := false) (t := true) (k := ()) rfl rfl rfl rfl
    (fun h => h.false true) (fun h => h.false true)

/-- A labeled terminal with a mover requires no impossible action. -/
private abbrev terminal : FiniteImperfectGame Unit Unit where
  State := Unit
  InfoSet := Unit
  InfoAction := fun _ => Empty
  Action := fun _ => Empty
  next := fun _ => Empty.elim
  init := ()
  mover := fun _ => some ()
  info := fun _ => some ()
  actionEquiv := fun _ _ _ => Equiv.refl _
  payoff := fun _ _ => ()

example : Nonempty terminal.PureStrategyProfile := by
  refine ⟨fun _ k => False.elim ?_⟩
  obtain ⟨s, _, _, h⟩ := k.property
  exact h (inferInstanceAs (IsEmpty Empty))

example {A B C : Arena} (f : A.Hom B) (g : B.Hom C) {s t : A.State}
    (h : A.History s t) :
    (g.comp f).mapHistory h = g.mapHistory (f.mapHistory h) :=
  Arena.Hom.comp_mapHistory g f h

example {A : KernelArena} (s : A.State) (a : A.Action s) :
    ((KernelArena.Hom.id A).toSimulation.match_action
      (s := s) (t := s) rfl a).1 = a := rfl

/-- Bounded stochastic execution commutes with an isomorphism of history
unfoldings, stated through dot notation on the isomorphism. -/
example {A B : Arena} {s : A.State} {t : B.State}
    [(state : A.State) → Decidable (A.IsTerminal state)]
    [(state : B.State) → Decidable (B.IsTerminal state)]
    (e : (A.unfoldFrom s).Iso (B.unfoldFrom t))
    (sourcePolicy : A.StochasticHistoryPolicy s)
    (targetPolicy : B.StochasticHistoryPolicy t)
    (hpolicy : ∀ (history : A.HistoryFrom s) (hsource : ¬ A.IsTerminal history.1)
      (htarget : ¬ B.IsTerminal (e.stateEquiv history).1),
      (sourcePolicy history hsource).map (e.actionEquiv history) =
        targetPolicy (e.stateEquiv history) htarget)
    (current : A.HistoryFrom s) (fuel : ℕ) :=
  e.map_stochasticHistoryLawFrom sourcePolicy targetPolicy hpolicy current fuel

/-! ### Policy matches -/

section SimulationSpelling

variable {A B : KernelArena}
  [(state : A.State) → Decidable (IsEmpty (A.Action state))]
  [(state : B.State) → Decidable (IsEmpty (B.Action state))]

/-- A simulation-indexed match is built field by field with `where`. -/
private def rebuild (simulation : A.Simulation B) {sourcePolicy : A.Policy}
    {targetPolicy : B.Policy}
    (m : simulation.PolicyMatch sourcePolicy targetPolicy) :
    simulation.PolicyMatch sourcePolicy targetPolicy where
  terminal_iff := m.terminal_iff
  actionRel := m.actionRel
  actionCoupling := m.actionCoupling
  kernelCoupling := m.kernelCoupling

/-- The trace coupling is reached by dot notation through the simulation
spelling. -/
example (simulation : A.Simulation B) {sourcePolicy : A.Policy}
    {targetPolicy : B.Policy}
    (m : simulation.PolicyMatch sourcePolicy targetPolicy)
    {source : A.State} {target : B.State}
    (hrelated : simulation.Rel source target) (horizon : ℕ) :
    FiniteLaw.RelCoupling (List.Forall₂ simulation.Rel)
      (A.traceLawFrom sourcePolicy horizon source)
      (B.traceLawFrom targetPolicy horizon target) :=
  (rebuild simulation m).traceLawCoupling hrelated horizon

end SimulationSpelling

/-! `KernelArena.PolicyMatch` along a relation given directly. The source
arena has an action that its policy never plays. -/

private inductive SourceState
  | start
  | good
  | bad

private abbrev SourceAction : SourceState → Type
  | .start => Bool
  | _ => Empty

private abbrev sourceArena : KernelArena where
  State := SourceState
  Action := SourceAction
  next := fun
    | .start, action => FiniteLaw.pure (if action then .good else .bad)
    | .good, action => action.elim
    | .bad, action => action.elim

private abbrev TargetAction : Bool → Type
  | false => Unit
  | true => Empty

private abbrev targetArena : KernelArena where
  State := Bool
  Action := TargetAction
  next := fun
    | false, _ => FiniteLaw.pure true
    | true, action => action.elim

private instance (state : SourceState) : Decidable (IsEmpty (SourceAction state)) :=
  match state with
  | .start => isFalse fun h => h.false true
  | .good => isTrue inferInstance
  | .bad => isTrue inferInstance

private instance (state : Bool) : Decidable (IsEmpty (TargetAction state)) :=
  match state with
  | false => isFalse fun h => h.false ()
  | true => isTrue inferInstance

/-- `bad` is related to no target state. -/
private def rel : SourceState → Bool → Prop
  | .start, false => True
  | .good, true => True
  | _, _ => False

/-- The source actions that `sourcePolicy` plays. -/
private def played : (state : SourceState) → SourceAction state → Prop
  | .start, action => action = true
  | .good, _ => False
  | .bad, _ => False

private def sourcePolicy : sourceArena.Policy
  | .start, _ => FiniteLaw.pure true
  | .good, h => (h inferInstance).elim
  | .bad, h => (h inferInstance).elim

private def targetPolicy : targetArena.Policy
  | false, _ => FiniteLaw.pure ()
  | true, h => (h inferInstance).elim

/-- A match along `rel`. A simulation would also have to answer the unplayed
source action `false`, whose successor `bad` has no related target state. -/
private def relMatch : KernelArena.PolicyMatch rel sourcePolicy targetPolicy where
  terminal_iff := by
    intro source target h
    cases source <;> cases target <;> simp [rel] at h
    · exact ⟨fun e => (e.false true).elim, fun e => (e.false ()).elim⟩
    · exact ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  actionRel := fun {source _target} _ sourceAction _ => played source sourceAction
  actionCoupling := by
    intro source target h hs ht
    cases source <;> cases target <;> simp [rel] at h
    · exact FiniteLaw.relCouplingPure (R := fun (a : Bool) (_ : Unit) => played .start a) rfl
    · exact (hs inferInstance).elim
  kernelCoupling := by
    intro source target h sourceAction targetAction haction
    cases source <;> cases target <;> simp [rel] at h
    · simp only [played] at haction
      subst haction
      exact FiniteLaw.relCouplingPure (R := rel) trivial
    · exact sourceAction.elim

example (horizon : ℕ) :
    FiniteLaw.RelCoupling (List.Forall₂ rel)
      (sourceArena.traceLawFrom sourcePolicy horizon .start)
      (targetArena.traceLawFrom targetPolicy horizon false) :=
  relMatch.traceLawCoupling (source := .start) (target := false) trivial horizon

/-- A two-level no-chance tree: player `0` moves first, and its head child is
a node of player `1`. -/
private def twoLevel : GameTree (Fin 2) ℚ :=
  .Node 0 (.Node 1 (.Leaf fun i => if i = 0 then 1 else 2) [.Leaf fun _ => 3])
    [.Leaf fun _ => 4]

example (i : Fin 2) :
    StochasticGameTree.expectedPayoff StochasticGameTree.headPolicy
        (StochasticGameTree.ofGameTree twoLevel) i =
      GameTree.positionalOutcome StochasticGameTree.headPolicy.toPositional [] twoLevel i :=
  StochasticGameTree.expectedPayoff_ofGameTree _ _ _

/-- The positional outcome is computed by the kernel through the embedding. -/
example :
    GameTree.positionalOutcome
        (StochasticGameTree.headPolicy : StochasticGameTree.Policy (Fin 2) ℚ).toPositional
        [] twoLevel 1 = 2 := by
  rw [← StochasticGameTree.expectedPayoff_ofGameTree]
  decide +kernel

/-- Standard pure equilibria of the concrete tree exist. -/
example : ∃ τ, GameTree.IsStandardSubgamePerfect τ twoLevel :=
  GameTree.Kuhn_exists_standardSPE _

example : ∃ τ, GameTree.IsStandardNashEquilibrium τ twoLevel :=
  GameTree.Kuhn_exists_standardNE _

/-- Every positional reading of backward induction is standard subgame-perfect,
and hence a standard Nash equilibrium. -/
example {τ : GameTree.PositionalStrategy (Fin 2) ℚ}
    (hτ : (GameTree.optStrategy : GameTree.Strategy (Fin 2) ℚ).RealizedBy τ) :
    GameTree.IsStandardSubgamePerfect τ twoLevel ∧
      GameTree.IsStandardNashEquilibrium τ twoLevel :=
  have hspe := hτ.isSubgamePerfectOn_iff.mp
    (GameTree.optStrategy_isSubgamePerfect.toSubgamePerfectOn twoLevel)
  ⟨hspe, hspe.toStandardNashEquilibrium⟩

/-- The same continuation occurs twice. Its policy observes the chance index. -/
private def repeated : StochasticGameTree Unit ℚ :=
  .Chance 1 (fun _ => .Player () 1 fun j => .Leaf fun _ => if j = 0 then 0 else 2)
    StochasticGameTree.fairCoinLaw

private def followCoin : StochasticGameTree.Policy Unit ℚ :=
  fun path _ n _ => if path = [1] then Fin.last n else 0

example : StochasticGameTree.expectedPayoff followCoin repeated () = 1 := by
  decide +kernel

example : StochasticGameTree.expectedPayoffAtFuel 2 followCoin repeated () = 0 := by
  decide +kernel

example : StochasticGameTree.expectedPayoffAtFuel 3 followCoin repeated () = 1 := by
  decide +kernel

end ExtensiveGameClients
