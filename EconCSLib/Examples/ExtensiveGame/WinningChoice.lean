/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Winning.Chance
public import EconCSLib.GameTheory.ExtensiveGame.Winning.Determinacy
public import EconCSLib.GameTheory.ExtensiveGame.Winning.Topology
public import EconCSLib.Math.Probability.FiniteLaw.Measure

/-!
# A single decision with two possible winners

Player zero chooses a bit. The first listed action loses and the second wins.
We compute the backward winner using explicit data and check finite determinacy
separately. Both objectives are clopen. In the tied variant both moves win,
so backward induction keeps the first listed choice. Executing the policy
that chooses false gives player one a measurable almost-sure win even though
player one cannot force a pathwise win.
-/

@[expose] public section

open ExtensiveGame ExtensiveGame.ControlledObservedGame MeasureTheory

namespace Examples.WinningChoice

/-- The only action chooses which terminal bit is recorded. -/
abbrev board : ControlledGame (Fin 2) where
  State := Option Bool
  Action
    | none => Bool
    | some _ => Empty
  next
    | none, bit => some bit
  init := none
  mover := fun _ => some 0

/-- The bit chosen at the root is already a concrete action. -/
def realize :
    (s : board.State) → board.toArena.IsDecision s → (Bool ≃ board.Action s)
  | none, _ => Equiv.refl _
  | some _, h => (not_nonempty_iff.mpr (inferInstance : IsEmpty Empty) h).elim

/-- A constant information label suffices because only the root is a decision. -/
abbrev game : ControlledObservedGame (Fin 2) where
  base := board
  Observation := fun _ => Unit
  PublicObservation := Unit
  observe := fun _ _ => ()
  publicObserve := fun _ => ()
  publicOf := fun _ _ => ()
  observe_public := fun _ _ => rfl
  InfoState := fun _ => Unit
  infoObserve := fun _ _ => ()
  infoAt := fun _ _ _ _ => ()
  infoAt_observe := fun _ _ _ _ => rfl
  InfoAction := fun _ _ => Bool
  actionEquiv := fun h _ _ => realize h.1

/-- The empty history. -/
def root : board.History := Arena.HistoryFrom.nil _ _

/-- Player zero wins exactly when the chosen bit is true. -/
def winner (play : board.CompletePlay) : Fin 2 :=
  if (play.historyAt 1).1 = some true then 0 else 1

/-- Complementary winning events on legal complete plays. -/
def wins : board.WinningCondition := fun i => {play | winner play = i}

private theorem terminal_next (s : board.State) (a : board.Action s) :
    board.isTerminal (board.next s a) := by
  cases s with
  | none => exact ⟨Empty.elim⟩
  | some => nomatch a

private theorem only_root (h : board.History) (hd : board.toArena.IsDecision h.1) :
    h = root := by
  obtain ⟨_, path⟩ := h
  cases path with
  | nil => rfl
  | snoc _ a => exact (not_nonempty_iff.mpr (terminal_next _ a) hd).elim

private theorem bound : board.toArena.HasLengthBoundFrom board.init 1 := by
  intro finish path h
  cases path with
  | nil => contradiction
  | snoc _ a => exact terminal_next _ a

/-- The two-player game has perfect information, no chance and height one. -/
theorem structural : game.WellFoundedTwoPlayerHypotheses wins where
  wellFounded := bound.isWellFoundedFrom
  noChance := fun _ _ => ⟨0, rfl⟩
  perfectInformation := fun _ x y _ hx _ hy _ => (only_root x hx).trans (only_root y hy).symm
  zeroSum := by
    intro play
    change (winner play = 0 ∧ winner play ≠ 1) ∨ (winner play ≠ 0 ∧ winner play = 1)
    generalize winner play = i
    fin_cases i <;> decide

/-- Finite determinacy supplies a winning strategy for one of the players. -/
theorem determined : game.IsTwoPlayerDetermined wins := by
  classical
  apply FiniteTwoPlayerHypotheses.isTwoPlayerDetermined
  refine ⟨⟨1, bound, ?_, ?_⟩, structural.noChance, structural.perfectInformation,
    structural.zeroSum⟩
  · rintro ⟨s, _⟩
    cases s
    · exact inferInstanceAs (Fintype Bool)
    · exact inferInstanceAs (Fintype Empty)
  · intro i
    letI := Fintype.ofFinite (game.RepresentedInfo i)
    exact (⟨_, Fintype.equivFin _⟩, fun _ => inferInstanceAs (DecidableEq Bool))

/-- Search the false branch first. Terminals have no actions. -/
def actionList : (s : board.State) → List (board.Action s)
  | none => [false, true]
  | some _ => []

/-- Explicit search data with the losing action listed first. -/
def inductionData : game.BackwardInductionData wins where
  terminalDecidable
    | ⟨none, _⟩ => isFalse fun h => h.false false
    | ⟨some _, _⟩ => isTrue ⟨Empty.elim⟩
  terminalWinner h ht := winner (terminalReplay game h ht)
  terminalWinner_mem _ _ := rfl
  actions h := actionList h.1
  actions_complete := by
    rintro ⟨s, _⟩ bit
    cases s with
    | none => cases bit <;> simp [actionList]
    | some => nomatch bit
  representative i info := by
    have hi : 0 = i := by
      obtain ⟨w⟩ := info.2
      exact Option.some.inj w.mover
    subst i
    exact ⟨root, rfl, ⟨true⟩, rfl⟩

/-- Backward induction finds the second action and awards the game to zero. -/
theorem root_winner : backwardWinner structural inductionData root = 0 := by
  have ht : ¬board.isTerminal root.1 := fun h => h.false true
  rw [backwardWinner_eq]
  simp only [ht, ↓reduceDIte]
  have hm : game.playerAt structural.noChance root ht = 0 :=
    Option.some.inj (game.mover_playerAt structural.noChance root ht).symm
  rw [hm, ite_eq_left]
  refine ⟨true, inductionData.actions_complete _ _, ?_⟩
  rw [backwardWinner_eq_of_terminal _ _ _ (terminal_next none true)]
  rfl

/-- The root mover is the backward winner, so the winning move selector applies. -/
theorem root_mover :
    board.mover root.1 = some (backwardWinner structural inductionData root) :=
  congrArg some root_winner.symm

/-- The search skips the first listed action because it loses. -/
theorem backwardAction_eq_true :
    backwardAction structural inductionData root root_mover ⟨true⟩ = true := by
  have h := backwardWinner_backwardAction structural inductionData root root_mover ⟨true⟩
  cases ha : backwardAction structural inductionData root root_mover ⟨true⟩ with
  | true => rfl
  | false =>
    rw [ha, root_winner, backwardWinner_eq_of_terminal _ _ _ (terminal_next none false)] at h
    exact (one_ne_zero h).elim

/-- Player zero has a pathwise winning strategy. -/
theorem zero_wins : ∃ s, game.HasPathwiseWinningStrategy wins 0 s := by
  rw [← root_winner]
  exact ⟨_, backwardStrategy_hasPathwiseWinningStrategy structural inductionData⟩

/-- Exclusivity rules out a pathwise winning strategy for player one. -/
theorem one_cannot_force_win : ¬∃ s, game.HasPathwiseWinningStrategy wins 1 s := fun h =>
  not_both_havePathwiseWinningStrategy structural.noChance structural.zeroSum.isExclusive
    ⟨zero_wins, h⟩

private theorem decided : Arena.WinningConditionFrom.HasFinitePrefixDecision wins := by
  intro i play
  refine ⟨1, fun other h => ?_⟩
  change winner other = i ↔ winner play = i
  unfold winner
  rw [h 1 le_rfl]

/-- The first move decides both objectives. -/
theorem clopen_objectives : Arena.WinningConditionFrom.IsPrefixOpen wins ∧
    Arena.WinningConditionFrom.IsPrefixClosed wins :=
  ⟨fun i => (decided i).isPrefixOpenOn, fun i => (decided i).isPrefixClosedOn⟩

/-- Every play now wins for the mover, so the first listed legal move suffices. -/
def tied : board.WinningCondition := fun i => {_play | i = 0}

theorem tiedStructural : game.WellFoundedTwoPlayerHypotheses tied where
  wellFounded := structural.wellFounded
  noChance := structural.noChance
  perfectInformation := structural.perfectInformation
  zeroSum := fun _ => Or.inl ⟨rfl, by change (1 : Fin 2) ≠ 0; decide⟩

/-- Test the same traversal order with a constant terminal winner. -/
def tiedData : game.BackwardInductionData tied where
  terminalDecidable := inductionData.terminalDecidable
  terminalWinner _ _ := 0
  terminalWinner_mem _ _ := rfl
  actions := inductionData.actions
  actions_complete := inductionData.actions_complete
  representative := inductionData.representative

/-- Both branches win for the root mover. -/
theorem tiedMover :
    board.mover root.1 = some (backwardWinner tiedStructural tiedData root) := by
  have ht : ¬board.isTerminal root.1 := fun h => h.false true
  rw [backwardWinner_eq]
  simp only [ht, ↓reduceDIte]
  have hm : game.playerAt tiedStructural.noChance root ht = 0 :=
    Option.some.inj (game.mover_playerAt tiedStructural.noChance root ht).symm
  rw [hm, ite_eq_left]
  refine ⟨false, tiedData.actions_complete _ _, ?_⟩
  rw [backwardWinner_eq_of_terminal _ _ _ (terminal_next none false)]
  rfl

/-- The complete play in which player zero chooses false. -/
def loss : board.CompletePlay :=
  terminalReplay game ⟨some false, root.2.snoc false⟩ ⟨Empty.elim⟩

/-- Use the discrete measurable space on histories in this example. -/
local instance : MeasurableSpace board.History := ⊤

/-- A singleton history is measurable in the discrete space. -/
local instance : MeasurableSingletonClass board.History := by infer_instance

open scoped FiniteLaw.MeasureNotation

/-- A terminal bit has no available action. -/
local instance terminalDecidable (s : board.State) : Decidable (board.toArena.IsTerminal s) :=
  match s with
  | none => isFalse fun h => h.false false
  | some _ => isTrue ⟨Empty.elim⟩

/-- Player zero takes the losing action at the only decision. -/
def losePolicy : board.toArena.StochasticHistoryPolicy board.init
  | ⟨none, _⟩, _ => FiniteLaw.pure false
  | ⟨some _, _⟩, h => (h ⟨Empty.elim⟩).elim

/-- Execute the policy for one step, then replay the terminal history. -/
def lossLaw : FiniteLaw (ℕ → board.History) :=
  Arena.FiniteCompletePath.law losePolicy root 1

private theorem one_step :
    board.toArena.stochasticHistoryLawFrom losePolicy root 1 =
      FiniteLaw.pure ⟨some false, root.2.snoc false⟩ := by
  rw [Arena.stochasticHistoryLawFrom_succ_of_not_terminal losePolicy root 0
    (fun h => h.false false)]
  simp only [root, Arena.HistoryFrom.nil, losePolicy, FiniteLaw.pure_bind,
    Arena.stochasticHistoryLawFrom_zero]

private theorem terminated (final : board.History)
    (pos : (board.toArena.stochasticHistoryLawFrom losePolicy root 1).HasPositiveAtom final) :
    board.toArena.IsTerminal final.1 := by
  rw [one_step, FiniteLaw.hasPositiveAtom_pure_iff] at pos
  rw [pos]
  exact ⟨Empty.elim⟩

private theorem lossLaw_eq : lossLaw = FiniteLaw.pure loss.historyAt := by
  rw [lossLaw, Arena.FiniteCompletePath.law, one_step, FiniteLaw.pure_map]
  congr 1
  funext n
  cases n <;> rfl

private theorem loss_event : wins.winningPathEvent 1 = {loss.historyAt} := by
  ext path
  constructor
  · rintro ⟨legal, hw⟩
    have first := legal.2 0
    rw [legal.1] at first
    rcases first with hs | ⟨bit, hbit⟩
    · exact (hs.1.false false).elim
    change (if (path 1).1 = some true then (0 : Fin 2) else 1) = 1 at hw
    rw [hbit] at hw
    cases bit with
    | true => exact (zero_ne_one hw).elim
    | false =>
      let play := Arena.CompletePlayFromHistory.ofPath path legal
      have h : play.historyAt 1 = ⟨some false, root.2.snoc false⟩ := hbit
      have ht : board.isTerminal (play.historyAt 1).1 := by rw [h]; exact ⟨Empty.elim⟩
      have replay : terminalReplay game (play.historyAt 1) ht = play :=
        play.prependHistory_stutter_eq_of_terminal 1 ht
      simp only [h] at replay
      exact congrArg Arena.CompletePlayFromHistory.historyAt replay.symm
  · rintro rfl
    exact ⟨loss.isCompletePlayPathFrom, rfl⟩

/-- The executed policy supplies both the required marginals and almost-sure
legal transitions. Its unique legal path makes player one win. -/
theorem lossLaw_winning :
    wins.MeasurableAlmostSureWinningUnder ⟨μ[lossLaw.atoms], lossLaw.measure_isProbability⟩ 1 := by
  refine ⟨?_, ?_⟩
  · unfold Arena.WinningConditionFrom.IsMeasurableWinningPathEvent
    rw [loss_event]
    exact measurableSet_singleton _
  have marginal (n : ℕ) :
      μ[lossLaw.atoms].map (fun path => path n) =
        μ[(Arena.pathMarginal losePolicy root n).atoms] := by
    rw [FiniteLaw.measure_map _ _ (measurable_pi_apply n)]
    exact FiniteLaw.measure_eq_of_equivalent
      (Arena.FiniteCompletePath.law_marginal losePolicy root 1 terminated n)
  have transition : ∀ᵐ path ∂μ[lossLaw.atoms],
      ∀ n, Arena.IsLegalAbsorbingTransition losePolicy (path n) (path (n + 1)) := by
    rw [lossLaw_eq, FiniteLaw.measure_pure, ae_dirac_eq]
    apply Arena.FiniteCompletePath.law_legalTransition losePolicy root 1 terminated
    change lossLaw.HasPositiveAtom loss.historyAt
    rw [lossLaw_eq, FiniteLaw.hasPositiveAtom_pure_iff]
  have legal := Arena.pathLaw_ae_isCompletePlayPathFrom losePolicy root
    ⟨μ[lossLaw.atoms], lossLaw.measure_isProbability⟩ marginal transition
  filter_upwards [legal, transition] with path hp ht
  have first := ht 0
  rw [hp.1] at first
  rcases first with hs | ⟨_, bit, hpos, hbit⟩
  · exact (hs.1.false false).elim
  have hb : bit = false := (FiniteLaw.hasPositiveAtom_pure_iff false bit).mp hpos
  subst bit
  refine ⟨hp, ?_⟩
  change (if (path 1).1 = some true then (0 : Fin 2) else 1) = 1
  rw [hbit]
  rfl

/-- The policy certificate specializes to the point mass on the losing play. -/
theorem one_wins_almost_surely :
    wins.IsAlmostSurelyWinningUnder ⟨Measure.dirac loss.historyAt, inferInstance⟩ 1 := by
  have h := lossLaw_winning.almostSure
  change wins.AEWinningUnder μ[lossLaw.atoms] 1 at h
  rw [lossLaw_eq, FiniteLaw.measure_pure] at h
  exact h

end Examples.WinningChoice
