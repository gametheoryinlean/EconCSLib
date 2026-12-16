/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/

import EconCSLib

/-!
# Core game-form and effective probability signatures

Use the stable aggregate as a client. The strategy and outcome spaces of
the two law-valued games may live in independent universes.
-/

universe u v w x y

variable {N : Type u} {U : Type v}

example (G : GameForm N) : G.Profile → G.Outcome := @GameForm.outcome N G
example (G : GameForm N) : (G.Outcome → N → U) → StrategicGame N U :=
  @GameForm.toStrategicGame N G U
example [d : DecidableEq N] [o : Preorder U] (G : GameForm N) :
    (G.Outcome → N → U) → G.Profile → Prop := @GameForm.IsNash N U d o G
example [d : DecidableEq N] (G H : GameForm N) : G.Hom H → G.Profile → Prop :=
  @GameForm.Hom.OutcomeDeviationCompleteAt N G H d
example [d : DecidableEq N] [o : Preorder U] (G : ContinuationGameForm N) :
    (G.Root → G.Outcome → N → U) → G.Profile → Prop :=
  @ContinuationGameForm.IsNashOnRoots N U d o G
example (G : IndexedContinuationGameForm N) :
    G.Horizon → G.Root → G.Profile → G.Outcome := @IndexedContinuationGameForm.outcome N G

-- The source and target can have different root, strategy and outcome types.
-- Forward transfer only needs root coverage on the target side.
example [d : DecidableEq N] [o : Preorder U] (G H : ContinuationGameForm N)
    (u : G.Root → G.Outcome → N → U) (v : H.Root → H.Outcome → N → U)
    (S : G.Simulation H) (s : G.Profile) :
    S.UtilityCompatible u v →
    (∀ t, H.IsDeclaredRoot t → ∃ r, ∃ h : S.RootRel r t,
      (S.atHom r t h).OutcomeDeviationCompleteAt s) →
    G.IsNashOnRoots u s → H.IsNashOnRoots v (S.mapProfile s) :=
  fun hu =>
    @ContinuationGameForm.IsNashOnRoots.mapSimulation_of_outcomeDeviationCompleteAt
      N U d o G H u v S hu s

section Laws

variable (G : LawGameForm.{u,v,w} N) (H : LawGameForm.{u,x,y} N)

example : (G.Outcome → H.Outcome) → G.Profile → H.Profile → Prop :=
  @LawGameForm.RealizesVia N G H
example : (G.Outcome → H.Outcome) → G.Profile → H.Profile → Prop :=
  @LawGameForm.RealizesInDistribution N G H
example (s : G.Profile) (t : H.Profile) (f : G.Outcome → H.Outcome)
    [d : DecidableEq N] (r : H.Outcome → N → ℚ) :
    G.RealizesInDistribution H f s t →
    (∀ i (b : H.Strategy i), ∃ a : G.Strategy i,
      G.RealizesInDistribution H f (G.deviate s i a) (H.deviate t i b)) →
    G.IsNash (fun law i => law.expectRat (fun z => r (f z) i)) s →
    H.IsNash (fun law i => law.expectRat (fun z => r z i)) t :=
  @LawGameForm.IsNash.map_of_realizesInDistribution N G H s t f d r

-- A client can still supply compatibility as a pointwise equation on laws.
example [DecidableEq N] [Preorder U] (f : G.Hom H)
    (u : FiniteLaw G.Outcome → N → U) (v : FiniteLaw H.Outcome → N → U)
    (hu : ∀ (p : FiniteLaw G.Outcome) i, v (p.map f.outcomeMap) i = u p i)
    (hs : f.StrategySurjective) (s : G.Profile) :
    G.IsNash u s ↔ H.IsNash v (f.mapProfile s) :=
  f.isNash_iff_of_strategySurjective hu hs s

end Laws

open EffectiveProbability

example : RatOracle → (ε : ℚ) → 0 < ε → NonemptyInterval ℚ := RatOracle.query
example : EffectiveLaw N → SimpleObservable N → RatOracle := @EffectiveLaw.expect N
example : EffectiveLaw N → EffectiveKernel N U → EffectiveLaw U := @EffectiveLaw.bind N U
example : SimpleObservable UniformUnitInterval.EventCode → ℚ := UniformUnitInterval.expectRat
