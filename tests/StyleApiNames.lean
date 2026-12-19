/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import EconCSLib
import EconCSLib.Examples.Online.SingleItemAuction
import EconCSLib.GameTheory.ExtensiveGame.BehaviorStrategy
import EconCSLib.Math.Probability.FiniteLaw.Coupling
import EconCSLib.OpenProblem.New.Complexity.WordRAM.Interaction

/-!
# Exported names from the v4.36 migration table

Keep aliases out of the library while checking that clients can refer to each new name,
including projection functions and declarations in opt-in modules.
-/

noncomputable section

example := @Online.Auction.SampleThenThreshold.Favorable.maxPosition
example := @Online.Auction.SampleThenThreshold.Favorable.secondPosition
example := @ExtensiveGame.subgameAtActionFintype
example := @ExtensiveGame.subgameAtIsEmptyDecidable
example := @ExtensiveGame.reachableSubgameAtActionFintype
example := @ExtensiveGame.reachableSubgameAtIsEmptyDecidable
example := @StrategicGame.evaluateAtMixed
example := @StrategicGame.mixedG
example := @StrategicGame.gFunction
example := @StrategicGame.nashMapAux
example := @StrategicGame.nashMap
example := @MatrixGame.guaranteeI
example := @MatrixGame.guaranteeII
example := @roomSeq
example := @roomPointSeq
example := @mkSubseq
example := @totalCard
example := @prefixSum
example := @indexSplit
example := @indexCombine
example := @zUniform
example := @projectToProduct
example := @embedFromProduct
example := @IndexedLOrder.candidateSet
example := @IndexedLOrder.IsMaximalCandidate
example := @IndexedLOrder.mElement
example := @IndexedLOrder.pickColorfulPoint
example := @FiniteLaw.relCouplingRefl
example := @FiniteLaw.relCouplingPure
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputModel
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputProgram
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputCoefficient
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.inputExponent
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputModel
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputProgram
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputCoefficient
example := @EconCSLib.OpenProblem.New.WordRAM.Search.Reduction.outputExponent
example := @SocialChoice.FairDivision.Divisible.stromPiece
example := @SocialChoice.FairDivision.Divisible.stromValue
example := @SocialChoice.Voting.HasNonemptyDecisiveSetOfSize
example := @SocialChoice.Voting.MarginPos

open BayesianSingleItemAuction

example := @expectedSellerRevenue_eq_myersonPaymentRevenue_of_isDSIC_of_isZeroNormalized
example := @virtualSurplusMaximizingAuction_optimalAmongFeasibleICIRIntegrable_of_isRegular
example := @virtualSurplusMaximizingAuction_optimalAmongRevenueComparable
example := @virtualSurplusMaximizingAuction_optimalAmongRevenueUpperBounded
example := @virtualSurplusMaximizingAuction_isIC_and_IR_onSupport_of_isRegular
example := @interimEnvelopeFormula_and_paymentFormula_of_IC_of_hasInterimEnvelopeDerivative
example := @interimExpectedPayment_le_alloc_mul_sub_integral_of_IC_of_IR_onSupport

end

section WordRAM

open EconCSLib.OpenProblem.New.WordRAM

-- Imported definitions reduce on symbolic inputs and concrete instructions.
example (w : ℕ) (xs : List ℕ) : (MachineState.initial w xs).pc = 0 := rfl

example : (step 3 ⟨#[.constant 1 11]⟩ (MachineState.initial 3 [])).state.registers 1 = 3 :=
  rfl

example : (step 3 ⟨#[.div 1 0 1]⟩ (MachineState.initial 3 [2])).status = .faulted :=
  rfl

example : (run 3 ⟨#[.constant 1 11, .div 2 1 3]⟩ 2 []).cost = 2 := rfl

example :
    (Interaction.step 3 (Interaction.randomOnly fun _ => some true) ⟨#[.randomBit 1]⟩
      { machine := MachineState.initial 3 [] }).state.randomBits = 1 := rfl

example :
    (Interaction.step 3 (Interaction.randomOnly fun _ => none) ⟨#[.randomBit 1]⟩
      { machine := MachineState.initial 3 [] }).status = .faulted := rfl

end WordRAM
