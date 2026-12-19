/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

-- EconCSLib: stable aggregate import

-- Foundation: abstract vocabulary
public import EconCSLib.Foundation.Player
public import EconCSLib.Foundation.Preference
public import EconCSLib.Foundation.Profile
public import EconCSLib.Foundation.Argmax
public import EconCSLib.Foundation.OrderedGroup
public import EconCSLib.Foundation.CostM
public import EconCSLib.Foundation.CostM.Cells
public import EconCSLib.Foundation.CostM.Visited

-- Foundation/Utility: utility theory (vNM, lotteries, affine transforms)
public import EconCSLib.Foundation.Utility.Basic
public import EconCSLib.Foundation.Utility.AffineTransform
public import EconCSLib.Foundation.Utility.Lottery
public import EconCSLib.Foundation.Utility.VNMAxioms

-- Algorithm: algorithmic vocabulary (online algorithms, etc.)
public import EconCSLib.Algorithm.Online

-- Math: infrastructure with no game vocabulary
public import EconCSLib.Math.Simplex.Weights
public import EconCSLib.Math.Simplex

-- Math/Probability
public import EconCSLib.Math.Probability.Effective
public import EconCSLib.Math.Probability.FiniteLaw
public import EconCSLib.Math.Probability.FiniteMarkovChain

-- Math/LinearAlgebra
public import EconCSLib.Math.LinearAlgebra.FourierMotzkin
public import EconCSLib.Math.LinearAlgebra.Farkas
public import EconCSLib.Math.LinearAlgebra.PerronFrobenius

-- Math/LinearProgramming
public import EconCSLib.Math.LinearProgramming.StrongDuality
public import EconCSLib.Math.LinearProgramming.StrongComplementarity

-- Math/FixedPoint
public import EconCSLib.Math.FixedPoint.Scarf
public import EconCSLib.Math.FixedPoint.Brouwer
public import EconCSLib.Math.FixedPoint.BrouwerProduct
public import EconCSLib.Math.FixedPoint.KKM

-- Math/Minimax
public import EconCSLib.Math.Minimax.MinimaxLoomis
public import EconCSLib.Math.Minimax.Loomis
public import EconCSLib.Math.Minimax.SkewSymmetric
public import EconCSLib.Math.Minimax.Minimax

-- GameTheory/GameForm
public import EconCSLib.GameTheory.GameForm

-- GameTheory/StrategicGame
public import EconCSLib.GameTheory.StrategicGame.Basic
public import EconCSLib.GameTheory.StrategicGame.BestResponse
public import EconCSLib.GameTheory.StrategicGame.Dominance
public import EconCSLib.GameTheory.StrategicGame.NashEquilibrium
public import EconCSLib.GameTheory.StrategicGame.Checker
public import EconCSLib.GameTheory.StrategicGame.PotentialGame
public import EconCSLib.GameTheory.StrategicGame.ESS
public import EconCSLib.GameTheory.StrategicGame.IESDS
public import EconCSLib.GameTheory.StrategicGame.CorrelatedEq
public import EconCSLib.GameTheory.StrategicGame.MixedStrategy
public import EconCSLib.GameTheory.StrategicGame.Nash

-- GameTheory/StrategicGame/ZeroSum
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.Basic
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.MatrixGame
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.MatrixGameNash
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.OptimalStrategySetPolytope
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.StrongComplementarity
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.StochasticMatrix
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.Antisymmetric

-- GameTheory/StrategicGame/ZeroSum/Learning
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.Learning.FictitiousPlay
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.Learning.Robinson
public import EconCSLib.GameTheory.StrategicGame.ZeroSum.Learning.Cesaro

-- GameTheory/ExtensiveGame (Arena-based, supports infinite games)
public import EconCSLib.GameTheory.ExtensiveGame.Basic
public import EconCSLib.GameTheory.ExtensiveGame.Strategy
public import EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite
public import EconCSLib.GameTheory.ExtensiveGame.Subgame
-- Finite perfect-information games (inductive GameTree, Kuhn + Zermelo)
public import EconCSLib.GameTheory.ExtensiveGame.GameTree
public import EconCSLib.GameTheory.ExtensiveGame.BackwardInduction
public import EconCSLib.GameTheory.ExtensiveGame.GameTreeSPE
public import EconCSLib.GameTheory.ExtensiveGame.GameTreeNE
public import EconCSLib.GameTheory.ExtensiveGame.GameTreePositional
public import EconCSLib.GameTheory.ExtensiveGame.PositionalSolver
public import EconCSLib.GameTheory.ExtensiveGame.GameTreeStrategicForm
public import EconCSLib.GameTheory.ExtensiveGame.FiniteArenaExtraction
public import EconCSLib.GameTheory.ExtensiveGame.StochasticGameTree
public import EconCSLib.GameTheory.ExtensiveGame.ImperfectInformation
public import EconCSLib.GameTheory.ExtensiveGame.Zermelo
public import EconCSLib.GameTheory.ExtensiveGame.ZeroSumGameTreeWithChance

-- GameTheory/CoalitionalGame
public import EconCSLib.GameTheory.CoalitionalGame.Basic
public import EconCSLib.GameTheory.CoalitionalGame.Core
public import EconCSLib.GameTheory.CoalitionalGame.ShapleyValue
public import EconCSLib.GameTheory.CoalitionalGame.ShapleyUniqueness

-- Social choice
public import EconCSLib.SocialChoice.Basic
public import EconCSLib.SocialChoice.Voting.Basic
public import EconCSLib.SocialChoice.Voting.Arrow
public import EconCSLib.SocialChoice.Voting.Decisive
public import EconCSLib.SocialChoice.Voting.VotingRules
public import EconCSLib.SocialChoice.Voting.ProfileSurgery
public import EconCSLib.SocialChoice.Voting.GibbardSatterthwaite

-- MarketDesign/Matching
public import EconCSLib.MarketDesign.Matching.Basic
public import EconCSLib.MarketDesign.Matching.GaleShapley
public import EconCSLib.MarketDesign.Matching.Optimal
public import EconCSLib.MarketDesign.Matching.RuralHospitals
public import EconCSLib.MarketDesign.Matching.Lattice

-- MechanismDesign/Auction
public import EconCSLib.MechanismDesign.Auction.MechBasic
public import EconCSLib.MechanismDesign.Auction.Transfer
public import EconCSLib.MechanismDesign.Auction.MechBayesian
public import EconCSLib.MechanismDesign.Auction.VCG
public import EconCSLib.MechanismDesign.Auction.Myerson
public import EconCSLib.MechanismDesign.Auction.AuctionBasic
public import EconCSLib.MechanismDesign.Auction.BayesianSingleItem
public import EconCSLib.MechanismDesign.Auction.Knapsack
public import EconCSLib.MechanismDesign.Auction.Vickrey
public import EconCSLib.MechanismDesign.Auction.ReserveVickrey
public import EconCSLib.MechanismDesign.Auction.FirstPrice
public import EconCSLib.MechanismDesign.Auction.OptimalSingleItem

-- Fair division
public import EconCSLib.SocialChoice.FairDivision.Basic
public import EconCSLib.SocialChoice.FairDivision.Cardinal
public import EconCSLib.SocialChoice.FairDivision.Fairness
public import EconCSLib.SocialChoice.FairDivision.Welfare
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Basic
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Instance
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Valuation
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Fairness
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Efficiency
public import EconCSLib.SocialChoice.FairDivision.Indivisible.SocialWelfare
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Checker
public import EconCSLib.SocialChoice.FairDivision.Indivisible.ImpossibilityEF
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Implications
public import EconCSLib.SocialChoice.FairDivision.Indivisible.EFX
public import EconCSLib.SocialChoice.FairDivision.Indivisible.RoundRobin
public import EconCSLib.SocialChoice.FairDivision.Indivisible.EnvyCycle
public import EconCSLib.SocialChoice.FairDivision.Indivisible.MMS
public import EconCSLib.SocialChoice.FairDivision.Divisible.Allocation
public import EconCSLib.SocialChoice.FairDivision.Divisible.Valuation
public import EconCSLib.SocialChoice.FairDivision.Divisible.Basic
public import EconCSLib.SocialChoice.FairDivision.Divisible.Instance
public import EconCSLib.SocialChoice.FairDivision.Divisible.UnitInterval
public import EconCSLib.SocialChoice.FairDivision.Divisible.EnvyFree
public import EconCSLib.SocialChoice.FairDivision.Divisible.CutAndChoose
public import EconCSLib.SocialChoice.FairDivision.Divisible.DubinsSpanier
public import EconCSLib.SocialChoice.FairDivision.Divisible.Existence

/-!
# EconCSLib

Stable aggregate import for the EconCSLib Lean library. Worked examples and
experimental open-problem interfaces remain available as opt-in imports.
-/
