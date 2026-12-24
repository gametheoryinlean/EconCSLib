/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.PerfectRecall
public import EconCSLib.GameTheory.ExtensiveGame.Observed.WellFormed
public import EconCSLib.GameTheory.ExtensiveGame.Winning.BasicCompat
public import EconCSLib.GameTheory.ExtensiveGame.Winning.Determinacy

/-!
# Payoff-aware logical-determinacy compatibility

The proved finite determinacy theorem is owned by the payoff-free controlled
carrier.  This module retains the finite `ObservedGame` predicate and
hypothesis names without making the canonical theorem import payoffs.
-/

@[expose] public section

namespace ExtensiveGame.ObservedGame

variable {N U : Type*} {G : ObservedGame N U}

/-- Pathwise winning strategies for a fixed player. -/
abbrev PathwiseWinningStrategies
    (G : ObservedGame N U)
    (W : G.base.toArena.WinningCondition G.base.init N)
    (i : N) :=
  {strategy : G.PureStrategy i //
    G.HasPathwiseWinningStrategy W i strategy}

/-- Some player has a pathwise robust pure winning strategy. -/
def HasSomePathwiseWinningStrategy
    (G : ObservedGame N U)
    (W : G.base.toArena.WinningCondition G.base.init N) : Prop :=
  ∃ (i : N) (strategy : G.PureStrategy i),
    G.HasPathwiseWinningStrategy W i strategy

/-- Package one explicit pathwise winning strategy. -/
theorem hasSomePathwiseWinningStrategy_of_hasPathwiseWinningStrategy
    {W : G.base.toArena.WinningCondition G.base.init N}
    {i : N} {strategy : G.PureStrategy i}
    (hwinning : G.HasPathwiseWinningStrategy W i strategy) :
    G.HasSomePathwiseWinningStrategy W :=
  ⟨i, strategy, hwinning⟩

/-- Constructive two-player pathwise determinacy. -/
def IsTwoPlayerDetermined
    (G : ObservedGame (Fin 2) U)
    (W : G.base.toArena.WinningCondition G.base.init (Fin 2)) : Prop :=
  (∃ strategy : G.PureStrategy 0,
      G.HasPathwiseWinningStrategy W 0 strategy) ∨
    (∃ strategy : G.PureStrategy 1,
      G.HasPathwiseWinningStrategy W 1 strategy)

/-- Existence of a pathwise winner is independent of endpoint payoffs. -/
theorem hasSomePathwiseWinningStrategy_iff_toControlled
    (W : G.base.toArena.WinningCondition G.base.init N) :
    G.HasSomePathwiseWinningStrategy W ↔
      G.toControlledObservedGame.HasSomePathwiseWinningStrategy W :=
  Iff.rfl

/-- Forgetting endpoint payoffs preserves two-player determinacy. -/
theorem isTwoPlayerDetermined_iff_toControlled
    {G : ObservedGame (Fin 2) U}
    (W : G.base.toArena.WinningCondition G.base.init (Fin 2)) :
    G.IsTwoPlayerDetermined W ↔ G.toControlledObservedGame.IsTwoPlayerDetermined W :=
  Iff.rfl

/-- The generic and explicit two-player predicates agree. -/
theorem hasSomePathwiseWinningStrategy_iff_isTwoPlayerDetermined
    {G : ObservedGame (Fin 2) U}
    {W : G.base.toArena.WinningCondition G.base.init (Fin 2)} :
    G.HasSomePathwiseWinningStrategy W ↔
      G.IsTwoPlayerDetermined W := by
  constructor
  · rintro ⟨i, strategy, hwinning⟩
    fin_cases i
    · exact Or.inl ⟨strategy, hwinning⟩
    · exact Or.inr ⟨strategy, hwinning⟩
  · rintro (hzero | hone)
    · rcases hzero with ⟨strategy, hwinning⟩
      exact ⟨0, strategy, hwinning⟩
    · rcases hone with ⟨strategy, hwinning⟩
      exact ⟨1, strategy, hwinning⟩

/-- Legacy payoff-aware finite determinacy hypothesis package. -/
structure FiniteTwoPlayerHypotheses
    (G : ObservedGame (Fin 2) U)
    (W : G.base.toArena.WinningCondition G.base.init (Fin 2)) : Type _ where
  /-- Uniform length bound and finite decision data. -/
  finiteEFG : G.FiniteEFGHypotheses
  noChance : G.base.NoChanceOnHistories
  perfectInformation : G.PerfectInformation
  zeroSum : W.IsTwoPlayerZeroSum

/-- Forget state payoffs from the legacy finite determinacy package. -/
def FiniteTwoPlayerHypotheses.toControlled
    {G : ObservedGame (Fin 2) U}
    {W : G.base.toArena.WinningCondition G.base.init (Fin 2)}
    (h : G.FiniteTwoPlayerHypotheses W) :
    G.toControlledObservedGame.FiniteTwoPlayerHypotheses W where
  finiteEFG := h.finiteEFG
  noChance := h.noChance
  perfectInformation := h.perfectInformation
  zeroSum := h.zeroSum

/-- Legacy payoff-aware finite determinacy is the canonical payoff-free
theorem under definitional payoff erasure. -/
theorem FiniteTwoPlayerHypotheses.isTwoPlayerDetermined
    {G : ObservedGame (Fin 2) U}
    {W : G.base.toArena.WinningCondition G.base.init (Fin 2)}
    (h : G.FiniteTwoPlayerHypotheses W) :
    G.IsTwoPlayerDetermined W :=
  (G.isTwoPlayerDetermined_iff_toControlled W).mpr h.toControlled.isTwoPlayerDetermined

/-- Exclusive no-chance two-player objectives cannot give both players a
pathwise winning strategy. -/
theorem not_both_havePathwiseWinningStrategy
    {G : ObservedGame (Fin 2) U}
    {W : G.base.toArena.WinningCondition G.base.init (Fin 2)}
    (hNoChance : G.base.NoChanceOnHistories)
    (hexclusive : W.IsExclusive) :
    ¬ ((∃ strategy : G.PureStrategy 0,
          G.HasPathwiseWinningStrategy W 0 strategy) ∧
        (∃ strategy : G.PureStrategy 1,
          G.HasPathwiseWinningStrategy W 1 strategy)) := by
  exact ControlledObservedGame.not_both_havePathwiseWinningStrategy
    (G := G.toControlledObservedGame) hNoChance hexclusive

end ExtensiveGame.ObservedGame
