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

end Laws

example {α : Type u} {β : Type v} {W : α → Type w} {Z : β → Type x}
    (base : α ≃ β) (fiber : ∀ i, W i ≃ Z (base i)) (i : α) (j : β) :
    base i = j → (W i ≃ Z j) :=
  @Equiv.fiberEquivAt α β W Z base fiber i j

open EffectiveProbability

example : RatOracle → (ε : ℚ) → 0 < ε → RatEnclosure := RatOracle.query
example : EffectiveLaw N → SimpleObservable N → RatOracle := @EffectiveLaw.expect N
example : EffectiveLaw N → EffectiveKernel N U → EffectiveLaw U := @EffectiveLaw.bind N U
example : SimpleObservable UniformUnitInterval.EventCode → ℚ := UniformUnitInterval.expectRat
