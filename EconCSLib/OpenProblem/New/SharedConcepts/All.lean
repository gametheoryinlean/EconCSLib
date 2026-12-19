/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Foundation.Utility.Lottery
public import EconCSLib.MechanismDesign.Auction.VCG
public import EconCSLib.OpenProblem.New.SharedConcepts.Adapters
public import EconCSLib.OpenProblem.SubmodularWelfareDemandOracle
public import EconCSLib.SocialChoice.FairDivision.Divisible.Instance
public import EconCSLib.SocialChoice.FairDivision.Indivisible.Instance
public import EconCSLib.SocialChoice.FairDivision.Indivisible.MMS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shared mathematical concepts

Imports valuation, welfare, demand, fairness, lottery, and mechanism definitions.
-/
