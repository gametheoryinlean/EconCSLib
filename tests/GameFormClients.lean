/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib
import Lean.Elab.Command

/-!
# Public game-form and probability clients

A one-player form records the chosen Boolean as a point mass. An equivalent
implementation splits the winning atom and adds a zero-weight atom.
A second comparison holds the profile laws fixed and changes the reward.
An unmatched deviation can be profitable under one reward and harmless under another.
A two-player coordination form transfers Nash to a split-atom implementation
through matching unilateral deviations of either player.
-/

namespace GameFormClients

run_cmd do
  let env ← Lean.getEnv
  for name in [`EconCSLib.Math.Probability.Effective.Semantics,
      `EconCSLib.Math.Probability.Effective.Analytic,
      `EconCSLib.Math.Probability.Effective.UniformSemantics,
      `EconCSLib.Math.Probability.FiniteLaw.Measure,
      `EconCSLib.Math.Probability.RationalIntervalUnion.Volume,
      `EconCSLib.GameTheory.GameForm.LimitNash] do
    if env.header.modules.any (·.module == name) then
      throwError "Unexpected analytic import {name}"
  for entry in env.header.modules do
    if (`EconCSLib.Examples).isPrefixOf entry.module ||
        (`EconCSLib.OpenProblem).isPrefixOf entry.module then
      throwError "Unexpected root import {entry.module}"

private def splitWin : FiniteLaw Bool where
  atoms := [(true, 1/2), (false, 0), (true, 1/2)]
  normalized := by norm_num

private def choice (encode : Bool → FiniteLaw Bool) : LawGameForm Unit where
  Strategy _ := Bool
  Outcome := Bool
  outcomeLaw s := encode (s ())

private def direct := choice FiniteLaw.pure
private def split := choice fun b => if b then splitWin else FiniteLaw.pure false
private def stuck := choice fun _ => FiniteLaw.pure false

private def reward (b : Bool) (_ : Unit) : ℚ := if b then 1 else 0

private theorem sameLaw (s : Unit → Bool) :
    direct.RealizesInDistribution split id s s := by
  change ((FiniteLaw.pure (s ())).map id).Equivalent
    (if s () then splitWin else FiniteLaw.pure false)
  rw [FiniteLaw.map_id]
  cases s () with
  | false => exact FiniteLaw.Equivalent.refl _
  | true =>
    intro v
    change (1 : ℚ) * v true + 0 =
      1/2 * v true + (0 * v false + (1/2 * v true + 0))
    ring

-- The lengths distinguish the representations, despite equality in distribution.
example : ¬ direct.RealizesVia split id (fun _ => true) (fun _ => true) := by
  intro h
  have bad : (1 : ℕ) = 3 := congrArg (fun law : FiniteLaw Bool => law.atoms.length) h
  contradiction

example : split.IsNash (fun p i => p.expectRat (fun b => reward b i)) (fun _ => true) := by
  refine LawGameForm.IsNash.map_of_realizesInDistribution
    (G := direct) (H := split) (f := id) (s := fun _ => true) (t := fun _ => true)
    reward (sameLaw _) (fun i b => ⟨b, sameLaw (Function.update (fun _ => true) i b)⟩) ?_
  intro i b
  cases i
  change Bool at b
  change (FiniteLaw.pure (Function.update (fun _ : Unit => true) () b ())).expectRat
    (fun x => reward x ()) ≤ (FiniteLaw.pure true).expectRat (fun x => reward x ())
  cases b <;> simp [reward]

-- The baseline law agrees at false, but only the target can switch to true.
example :
    stuck.RealizesInDistribution direct id (fun _ => false) (fun _ => false) ∧
    stuck.IsNash (fun p i => p.expectRat (fun b => reward b i)) (fun _ => false) ∧
    ¬ direct.IsNash (fun p i => p.expectRat (fun b => reward b i)) (fun _ => false) := by
  refine ⟨FiniteLaw.Equivalent.of_eq (FiniteLaw.map_id _), fun _ _ => le_rfl, ?_⟩
  intro hn
  have bad := hn () true
  change (FiniteLaw.pure (Function.update (fun _ : Unit => false) () true ())).expectRat
    (fun x => reward x ()) ≤ (FiniteLaw.pure false).expectRat (fun x => reward x ()) at bad
  norm_num [reward] at bad

-- Reverse the rewards. Switching to true still has no matching source law,
-- but now pays less. Both profiles are Nash for this particular reward.
private def reversed (b : Bool) : ℚ := if b then 0 else 1

example :
    stuck.RealizesInDistribution direct id (fun _ => false) (fun _ => false) ∧
    stuck.IsNash (fun p _ => p.expectRat reversed) (fun _ => false) ∧
    direct.IsNash (fun p _ => p.expectRat reversed) (fun _ => false) ∧
    ¬ ∃ a : Bool, stuck.RealizesInDistribution direct id
      (stuck.deviate (fun _ => false) () a) (direct.deviate (fun _ => false) () true) := by
  refine ⟨FiniteLaw.Equivalent.of_eq (FiniteLaw.map_id _), fun _ _ => le_rfl, ?_, ?_⟩
  · intro i b
    cases i
    change Bool at b
    change (FiniteLaw.pure b).expectRat reversed ≤ (FiniteLaw.pure false).expectRat reversed
    cases b <;> norm_num [reversed]
  · rintro ⟨a, ha⟩
    have he := LawGameForm.realizesInDistribution_iff_expectRat.mp ha reversed
    change (FiniteLaw.pure false).expectRat reversed =
      (FiniteLaw.pure true).expectRat reversed at he
    norm_num [reversed] at he

-- Two players coordinate on a Boolean. The second implementation splits the
-- realized pair into two half-weight atoms, for every profile, so each
-- deviation of either player is matched by the same deviation in the source.
private def twice {α : Type} (x : α) : FiniteLaw α where
  atoms := [(x, 1/2), (x, 1/2)]
  normalized := by norm_num

private theorem pure_equivalent_twice {α : Type} (x : α) :
    (FiniteLaw.pure x).Equivalent (twice x) := by
  intro v
  change (1 : ℚ) * v x + 0 = 1/2 * v x + (1/2 * v x + 0)
  ring

private def pairForm (encode : Bool × Bool → FiniteLaw (Bool × Bool)) :
    LawGameForm (Fin 2) where
  Strategy _ := Bool
  Outcome := Bool × Bool
  outcomeLaw s := encode (s 0, s 1)

private def pairDirect := pairForm FiniteLaw.pure
private def pairSplit := pairForm twice

private def coordinate (x : Bool × Bool) (_ : Fin 2) : ℚ := if x.1 = x.2 then 1 else 0

private theorem pairSameLaw (s : Fin 2 → Bool) :
    pairDirect.RealizesInDistribution pairSplit id s s := by
  change ((FiniteLaw.pure (s 0, s 1)).map id).Equivalent (twice (s 0, s 1))
  rw [FiniteLaw.map_id]
  exact pure_equivalent_twice _

private theorem pairDirect_nash :
    pairDirect.IsNash (fun p i => p.expectRat (fun x => coordinate x i)) (fun _ => true) := by
  intro i b
  change Bool at b
  change (FiniteLaw.pure ((Function.update (fun _ : Fin 2 => true) i b) 0,
      (Function.update (fun _ : Fin 2 => true) i b) 1)).expectRat (fun x => coordinate x i) ≤
    (FiniteLaw.pure (true, true)).expectRat (fun x => coordinate x i)
  rw [FiniteLaw.expectRat_pure, FiniteLaw.expectRat_pure]
  fin_cases i <;> cases b <;> simp [coordinate, Function.update]

example :
    pairSplit.IsNash (fun p i => p.expectRat (fun x => coordinate x i)) (fun _ => true) :=
  LawGameForm.IsNash.map_of_realizesInDistribution (G := pairDirect) (H := pairSplit)
    (f := id) (s := fun _ => true) (t := fun _ => true) coordinate (pairSameLaw _)
    (fun _ b => ⟨b, pairSameLaw _⟩) pairDirect_nash

open EffectiveProbability.UniformUnitInterval

#guard expectRat (.indicator [(-1, 1/2), (1/4, 3/4), (1/4, 3/4)]) = 3/4
#guard expectRat (.indicator [(1, 0), (1/3, 1/3), (2, 3)]) = 0
#guard expectRat (.indicator [(-1, 2)]) = 1

-- Pulling back a signed observable through the constant uniform kernel.
#guard expectRat ((kernel EventCode).pullObservable
  (.add (.const 1) (.scale (-2) (.indicator [(1/4, 1)])))) = -1/2

-- A fixed index reuses the continuation theorem with semantic coverage.
example {N : Type*} [DecidableEq N] {G H : IndexedContinuationGameForm N}
    (f : G.Hom H) (n : G.Horizon) (s : G.Profile)
    (u : G.Horizon → G.Root → G.Outcome → N → ℚ)
    (v : H.Horizon → H.Root → H.Outcome → N → ℚ)
    (hu : f.UtilityCompatible u v) (hr : f.DeclaredRootSurjective)
    (hd : (f.atHom n).OutcomeDeviationCompleteAt s) :
    G.IsNashOnRootsAt (u n) n s ↔
      H.IsNashOnRootsAt (v (f.horizonMap n)) (f.horizonMap n) (f.mapProfile s) :=
  (f.atHom n).isNashOnRoots_iff_of_outcomeDeviationCompleteAt
    (f.atHom_utilityCompatible hu n) hr s hd

end GameFormClients
