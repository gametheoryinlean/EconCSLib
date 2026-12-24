/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.FiniteUnfolding

/-!
# Finite reachable-unfolding regressions

These examples separate finite compact state from finite extensive form.

* `loopObserved` has one compact state but an unbounded legal history, so no
  `FiniteEFGHypotheses` certificate can exist.
* `oneStepObserved` has the infinite ambient state type `Nat`, but its
  occurrence-sensitive reachable unfolding is finite.
* two distinct root actions in `oneStepObserved` merge at endpoint `1`; the
  finite unfolding keeps the two histories separate and a terminal outcome
  may distinguish them.
* `MergedChance` uses a fair first move. After both actions reach state one,
  chance repeats the chosen bit. The unfolding preserves both conditional
  laws and the bounded execution law.
-/

@[expose] public section

namespace FiniteReachableUnfolding

/-! ## Finite compact state with a cycle -/

/-- A single state with a self-loop. -/
abbrev loopArena : Arena where
  State := Unit
  Action := fun _ => Unit
  next := fun _ _ => ()

/-- The only player controls the loop. -/
abbrev loopBase : ExtensiveGame Unit Unit :=
  ExtensiveGame.ofArena loopArena () (fun _ => some ())
    (fun _ _ => ())

/-- Observe the self-loop with the standard state observation. -/
abbrev loopObserved : ExtensiveGame.ObservedGame Unit Unit :=
  ExtensiveGame.ObservedGame.completeInformation loopBase

/-- Traverse the loop the specified number of times. -/
def loopHistory : ∀ _length : ℕ,
    loopArena.History () ()
  | 0 => .nil
  | length + 1 => (loopHistory length).snoc ()

@[simp]
theorem loopHistory_length (length : ℕ) :
    (loopHistory length).length = length := by
  induction length with
  | zero =>
      rfl
  | succ length ih =>
      change (loopHistory length).length + 1 = length + 1
      rw [ih]

/-- A finite compact state type does not imply a finite EFG: the legal loop
violates every uniform history-length bound. -/
theorem loopObserved_not_finiteEFG :
    IsEmpty loopObserved.FiniteEFGHypotheses where
  false h := by
    have hterminal :=
      h.hasLengthBound
        (loopHistory h.lengthBound)
        (loopHistory_length h.lengthBound)
    exact hterminal.false ()

/-! ## Infinite ambient state with a finite reachable unfolding -/

/-- Two actions at zero both reach the terminal state one. -/
abbrev oneStepArena : Arena where
  State := Nat
  Action := fun state =>
    if state = 0 then Bool else Empty
  next := fun _state _action => 1

/-- The single player moves at zero and receives a trivial payoff. -/
abbrev oneStepBase : ExtensiveGame Unit Unit :=
  ExtensiveGame.ofArena
    oneStepArena 0
    (fun state => if state = 0 then some () else none)
    (fun _state _player => ())

/-- The observed game with one reachable decision. -/
abbrev oneStepObserved :
    ExtensiveGame.ObservedGame Unit Unit where
  base := oneStepBase
  Observation := fun _ => Unit
  PublicObservation := Unit
  observe := fun _ _ => ()
  publicObserve := fun _ => ()
  publicOf := fun _ _ => ()
  observe_public := by simp
  InfoState := fun _ => Unit
  infoObserve := fun _ _ => ()
  infoAt := fun _history _player _hmover _hnonterminal => ()
  infoAt_observe := by simp
  InfoAction := fun _ _ => Bool
  actionEquiv := by
    intro history player hmover _hnonterminal
    cases player
    have hstate : history.1 = 0 := by
      by_contra hne
      simp [oneStepBase, oneStepArena, hne] at hmover
    simpa [oneStepBase, oneStepArena, hstate] using
      (Equiv.refl Bool)

theorem oneStep_allDecisionInfoRepresented :
    oneStepObserved.AllDecisionInfoRepresented := by
  intro player information
  cases player
  cases information
  refine
    ⟨
      { history :=
          Arena.HistoryFrom.nil oneStepArena 0
        mover := by
          rfl
        decision := by
          exact ⟨false⟩
        infoAt_eq := rfl }⟩

theorem oneStep_decisionMoverCoherent :
    oneStepObserved.DecisionMoverCoherent := by
  change
    ∀ (history : oneStepArena.HistoryFrom 0) (player : Unit),
      (if history.1 = 0 then some () else none) = some player →
        Nonempty (if history.1 = 0 then Bool else Empty)
  intro history player hmover
  cases player
  by_cases hstate : history.1 = 0
  · simpa [hstate] using
      (show Nonempty Bool from ⟨false⟩)
  · simp [hstate] at hmover

theorem oneStep_hasLengthBound :
    oneStepArena.HasLengthBoundFrom (0 : Nat) 1 := by
  intro finish history hlength
  cases history with
  | nil =>
      simp at hlength
  | @snoc previous path action =>
      change IsEmpty
        (if (1 : Nat) = 0 then Bool else Empty)
      change IsEmpty Empty
      infer_instance

/-- One step and two actions suffice despite the infinite ambient state type. -/
def oneStepFiniteEFG :
    oneStepObserved.FiniteEFGHypotheses where
  lengthBound := 1
  hasLengthBound := oneStep_hasLengthBound
  finiteAction := by
    change
      ∀ history : oneStepArena.HistoryFrom 0,
        Fintype
          (if history.1 = 0 then Bool else Empty)
    intro history
    by_cases hstate : history.1 = 0
    · simpa [hstate] using
          (show Fintype Bool from inferInstance)
    · simpa [hstate] using
        (show Fintype Empty from inferInstance)
  finiteDecisionPresentation := by
    intro player
    cases player
    let information : oneStepObserved.RepresentedInfo () :=
      oneStepObserved.representedInfoAt
        (Arena.HistoryFrom.nil oneStepArena 0)
        () rfl ⟨false⟩
    letI : Unique (oneStepObserved.RepresentedInfo ()) := {
      default := information
      uniq := fun other => by
        apply Subtype.ext
        exact Subsingleton.elim _ _ }
    exact
      ⟨⟨1, Equiv.ofUnique _ _⟩,
        fun _information => inferInstance⟩

/-- The finite unfolding is genuinely enumerable despite its infinite
ambient compact state type. -/
example :
    Fintype oneStepFiniteEFG.toFiniteHistoryGame.State :=
  inferInstance

/-- History reaching one by choosing false. -/
def leftHistory :
    oneStepArena.HistoryFrom (0 : Nat) :=
  ⟨(1 : Nat),
    (Arena.History.nil :
      oneStepArena.History (0 : Nat) (0 : Nat)).snoc false⟩

/-- History reaching one by choosing true. -/
def rightHistory :
    oneStepArena.HistoryFrom (0 : Nat) :=
  ⟨(1 : Nat),
    (Arena.History.nil :
      oneStepArena.History (0 : Nat) (0 : Nat)).snoc true⟩

theorem merged_endpoint :
    leftHistory.1 = rightHistory.1 :=
  rfl

theorem distinct_histories :
    leftHistory ≠ rightHistory := by
  intro heq
  have hpath :
      (Arena.History.nil :
          oneStepArena.History (0 : Nat) (0 : Nat)).snoc false =
        (Arena.History.nil :
          oneStepArena.History (0 : Nat) (0 : Nat)).snoc true :=
    eq_of_heq (Sigma.ext_iff.mp heq).2
  cases hpath

/-- The unfolded state retaining the false action. -/
def leftState :
    oneStepFiniteEFG.toFiniteHistoryGame.State :=
  ⟨leftHistory, by
    change 1 ≤ 1
    omega⟩

/-- The unfolded state retaining the true action. -/
def rightState :
    oneStepFiniteEFG.toFiniteHistoryGame.State :=
  ⟨rightHistory, by
    change 1 ≤ 1
    omega⟩

/-- Occurrence-sensitive unfolding does not merge two histories merely
because their compact endpoints agree. -/
theorem distinct_unfolding_states :
    leftState ≠ rightState :=
  oneStepFiniteEFG.state_ne_of_originalHistory_ne
    distinct_histories

/-- Compare the complete one-step history, including its Boolean action. -/
local instance historyLeftDecidable (history : oneStepArena.HistoryFrom 0) :
    Decidable (history = leftHistory) := by
  rcases history with ⟨state, path⟩
  cases path with
  | nil => exact isFalse (by intro h; cases h)
  | @snoc previous path action =>
    cases path with
    | nil =>
      cases action
      · exact isTrue rfl
      · exact isFalse (by intro h; cases h)
    | snoc path previousAction => exact Empty.elim action

/-- Distinguish the two terminal occurrences by their full histories. -/
def routeTerminalOutcome :
    oneStepArena.TerminalOutcome (0 : Nat) Bool :=
  fun terminalHistory =>
    if terminalHistory.1 = leftHistory then false else true

theorem routeTerminalOutcome_left :
    routeTerminalOutcome
        ⟨leftHistory, by
          change IsEmpty
            (if (1 : Nat) = 0 then Bool else Empty)
          change IsEmpty Empty
          infer_instance⟩ =
      false := by
  classical
  simp [routeTerminalOutcome]

theorem routeTerminalOutcome_right :
    routeTerminalOutcome
        ⟨rightHistory, by
          change IsEmpty
            (if (1 : Nat) = 0 then Bool else Empty)
          change IsEmpty Empty
          infer_instance⟩ =
      true := by
  classical
  have hright : rightHistory ≠ leftHistory :=
    fun heq => distinct_histories heq.symm
  simp [routeTerminalOutcome, hright]

example :
    routeTerminalOutcome ⟨leftHistory, by exact ⟨Empty.elim⟩⟩ = false ∧
    routeTerminalOutcome ⟨rightHistory, by exact ⟨Empty.elim⟩⟩ = true := by
  exact ⟨routeTerminalOutcome_left, routeTerminalOutcome_right⟩

/-! ## Payoff-free preservation regressions -/

/-- Forgetting the irrelevant unit payoff produces the canonical payoff-free
presentation used by the finite preservation theorems. -/
abbrev oneStepControlled :
    ExtensiveGame.ControlledObservedGame Unit :=
  oneStepObserved.toControlledObservedGame

/-- The concrete finite certificate transports to the payoff-free carrier
without introducing a dummy objective. -/
def oneStepControlledFinite :
    oneStepControlled.FiniteEFGHypotheses where
  lengthBound := oneStepFiniteEFG.lengthBound
  hasLengthBound := oneStepFiniteEFG.hasLengthBound
  finiteAction := oneStepFiniteEFG.finiteAction
  finiteDecisionPresentation :=
    oneStepFiniteEFG.finiteDecisionPresentation

-- The root and the two one-step occurrences are distinct despite their shared endpoint.
example : Fintype.card oneStepControlledFinite.toFiniteHistoryGame.State = 3 := by
  decide +kernel

example : Fintype.card (oneStepControlledFinite.toFiniteHistoryGame.Action
    oneStepControlledFinite.toFiniteHistoryGame.init) = 2 := by
  decide +kernel

/-- A nontrivial external root presentation selecting the initial history and
the left terminal occurrence. -/
def selectedRoots :
    oneStepControlled.ContinuationRootPresentation where
  IsRoot := fun history =>
    history =
        Arena.HistoryFrom.nil
          oneStepControlled.base.toArena
          oneStepControlled.base.init ∨
      history = leftHistory
  init_isRoot := Or.inl rfl

/-- The custom root set is preserved exactly by the canonical finite
occurrence isomorphism. -/
theorem selectedRoots_preserved :
    ExtensiveGame.ControlledObservedGame.Iso.PreservesRootPresentations
        oneStepControlledFinite.toOriginalIso
        (oneStepControlledFinite.pullRootPresentation
          selectedRoots)
        selectedRoots :=
  ExtensiveGame.ControlledObservedGame.FiniteEFGHypotheses.toOriginalIso_preservesRootPresentation
    oneStepControlledFinite selectedRoots

/-- Classic recall is preserved and reflected by this finite unfolding. -/
theorem classic_recall_preserved :
    oneStepControlledFinite.toFiniteObservedGame.PerfectRecall ↔
      oneStepControlled.PerfectRecall :=
  oneStepControlledFinite.perfectRecall_iff

/-- Private-signal recall is preserved and reflected by this finite
unfolding. -/
theorem signal_recall_preserved :
    oneStepControlledFinite.toFiniteObservedGame.EventClockSignalPerfectRecall ↔
      oneStepControlled.EventClockSignalPerfectRecall :=
  oneStepControlledFinite.eventClockSignalPerfectRecall_iff

/-- Public-signal recall is preserved and reflected by this finite
unfolding. -/
theorem public_recall_preserved :
    ExtensiveGame.ControlledObservedGame.HasEventClockPublicPerfectRecall
        oneStepControlledFinite.toFiniteObservedGame ↔
      oneStepControlled.HasEventClockPublicPerfectRecall :=
  oneStepControlledFinite.eventClockPublicPerfectRecall_iff

/-! ## Two chance histories with one endpoint -/

namespace MergedChance

/-- Nature moves twice. The state records only the number of moves. -/
abbrev board : ControlledGame Empty where
  State := ℕ
  Action
    | 0 | 1 => Bool
    | _ => Empty
  next n _ := n + 1
  init := 0
  mover _ := none

/-- No player decisions are needed to test history-dependent chance. -/
abbrev game : ExtensiveGame.ControlledObservedGame Empty where
  base := board
  Observation _ := Unit
  PublicObservation := Unit
  observe _ _ := ()
  publicObserve _ := ()
  publicOf _ _ := ()
  observe_public _ _ := rfl
  InfoState _ := Empty
  infoObserve i := nomatch i
  infoAt _ i := nomatch i
  infoAt_observe _ i := nomatch i
  InfoAction i := nomatch i
  actionEquiv _ i := nomatch i

private theorem time_eq {n : board.State} (path : board.toArena.History board.init n) :
    path.length = n := by
  induction path with
  | nil => rfl
  | snoc path a ih => exact congrArg Nat.succ ih

/-- The only reachable states are zero, one and two. -/
def finite : game.FiniteEFGHypotheses where
  lengthBound := 2
  hasLengthBound := by
    intro n path h
    have hn : n = 2 := (time_eq path).symm.trans h
    subst n
    exact ⟨Empty.elim⟩
  finiteAction
    | ⟨0, _⟩ | ⟨1, _⟩ => inferInstanceAs (Fintype Bool)
    | ⟨_ + 2, _⟩ => inferInstanceAs (Fintype Empty)
  finiteDecisionPresentation i := nomatch i

/-- Recover the first move from the merged endpoint’s typed history. -/
def bitAtOne : board.toArena.History board.init 1 → Bool
  | .snoc _ bit => bit

/-- Positive mass on each possible first action. -/
def coin : FiniteLaw Bool := ⟨[(false, 1 / 2), (true, 1 / 2)], by decide +kernel⟩

/-- Flip a fair coin, then repeat the same bit at the shared state. -/
def kernel : (h : board.History) → board.isChanceState h.1 → FiniteLaw (board.Action h.1)
  | ⟨0, _⟩, _ => coin
  | ⟨1, path⟩, _ => FiniteLaw.pure (bitAtOne path)
  | ⟨_ + 2, _⟩, hc => (hc.2 ⟨Empty.elim⟩).elim

/-- The unfolded game starts at the length-zero history. -/
def start : finite.toFiniteObservedGame.base.History := Arena.HistoryFrom.nil _ _

/-- Both first moves enter the same compact state but leave different histories. -/
def after (bit : Bool) : finite.toFiniteObservedGame.base.History :=
  ⟨_, start.2.snoc bit⟩

example : finite.pullDiscreteChanceKernel kernel start ⟨rfl, fun h => h.false true⟩ = coin := rfl

example (bit : Bool) :
    finite.pullDiscreteChanceKernel kernel (after bit) ⟨rfl, fun h => h.false true⟩ =
      FiniteLaw.pure bit := rfl

/-- Only states zero and one admit moves on the compact board. -/
local instance terminal : (s : board.State) → Decidable (board.isTerminal s)
  | 0 | 1 => isFalse fun h => h.false false
  | _ + 2 => isTrue ⟨Empty.elim⟩

/-- Test terminality at the original endpoint of an unfolded history. -/
local instance (s : finite.toFiniteObservedGame.base.State) :
    Decidable (finite.toFiniteObservedGame.base.isTerminal s) :=
  terminal (finite.originalHistory s).1

-- The actual two-step law is covered by the general transport theorem.
example := finite.mapBehavioralHistoryLaw kernel (fun i => nomatch i) start 2

end MergedChance

end FiniteReachableUnfolding
