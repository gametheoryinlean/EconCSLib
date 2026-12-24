/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.StrategicGame.NashEquilibrium
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Preorder.Finite

/-!
# EconCSLib.GameTheory.StrategicGame.IESDS

Iterated elimination of strictly dominated strategies (IESDS) and rationalizability.

## Main definitions

* `Survives G n i s` — strategy `s` survives round `n` of elimination
* `IsRationalizable G i s` — survives all rounds
* `IsDominanceSolvable G` — IESDS yields a unique profile

## Main results

* `Survives.mono` — survival is monotone decreasing in rounds
* `IsNashEquilibrium.isRationalizable` — Nash strategies are rationalizable [MSZ 4.31]
* `exists_rationalizable_ge` — against surviving opponents a rationalizable action
  does at least as well as any specified deviation
* `dominance_solvable_unique_nash` — with finite strategy spaces the unique
  survivor is the unique pure Nash equilibrium [MFoGT, Cor. 4.5.5]

## References

* [MSZ] Section 4.2, Theorems 4.31, 4.33, 4.37
* [MFoGT] Laraki, Renault and Sorin, *Mathematical Foundations of Game Theory*,
  Corollary 4.5.5 (finite strategies, using this module’s elimination rule)
-/

namespace StrategicGame

variable {N U : Type*} [DecidableEq N] [Preorder U]

open StrategicGame

/-- A strategy survives round `n` of iterated strict dominance elimination.
    Round 0: all strategies survive.
    Round n+1: `s` survives if it survived round `n` and is not strictly
    dominated by any round-n survivor. -/
def Survives (G : StrategicGame N U) : ℕ → (i : N) → G.strategy i → Prop
  | 0 => fun _ _ => True
  | n + 1 => fun i s =>
      G.Survives n i s ∧
      ¬ ∃ t : G.strategy i, G.Survives n i t ∧
        ∀ σ : G.Profile, (∀ j, G.Survives n j (σ j)) →
          G.payoff (deviate σ i s) i < G.payoff (deviate σ i t) i

/-- Survival at round n+1 implies survival at round n. -/
theorem Survives.prev {G : StrategicGame N U} {n : ℕ} {i : N} {s : G.strategy i}
    (h : G.Survives (n + 1) i s) : G.Survives n i s :=
  h.1

/-- Survival is monotone: later rounds ⊆ earlier rounds. -/
theorem Survives.mono {G : StrategicGame N U} {m n : ℕ} (hmn : m ≤ n)
    {i : N} {s : G.strategy i} (h : G.Survives n i s) : G.Survives m i s := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.prev

/-- A strategy is rationalizable if it survives all rounds. -/
def IsRationalizable (G : StrategicGame N U) (i : N) (s : G.strategy i) : Prop :=
  ∀ n, G.Survives n i s

/-- Nash equilibrium strategies survive all rounds. [MSZ 4.31] -/
theorem IsNashEquilibrium.survives {G : StrategicGame N U}
    {σ : G.Profile} (hN : IsNashEquilibrium G σ) :
    ∀ (n : ℕ) (i : N), G.Survives n i (σ i) := by
  intro n; induction n with
  | zero => intro _; trivial
  | succ n ih =>
    intro i; refine ⟨ih i, ?_⟩
    intro ⟨t, _, hdom⟩
    -- Specialize dominance to the Nash profile, which survives this round by induction.
    have hd := hdom σ ih
    rw [Profile.deviate_self] at hd
    exact hd.not_ge (hN i t)

/-- Nash strategies are rationalizable. -/
theorem IsNashEquilibrium.isRationalizable {G : StrategicGame N U}
    {σ : G.Profile} (hN : IsNashEquilibrium G σ) (i : N) :
    G.IsRationalizable i (σ i) :=
  fun n => hN.survives n i

/-- A game is dominance-solvable if IESDS yields a unique surviving profile. -/
def IsDominanceSolvable (G : StrategicGame N U) : Prop :=
  ∃! σ : G.Profile, ∀ i, ∀ n, G.Survives n i (σ i)

/-- Against a profile of rationalizable strategies, every deviation payoff is bounded
above by one attained by a rationalizable action. Only the deviator needs finitely
many strategies. Here rationalizability means survival under pure strict dominance. -/
theorem exists_rationalizable_ge {G : StrategicGame N U} {σ : G.Profile}
    (hσ : ∀ j, G.IsRationalizable j (σ j)) (i : N) [Finite (G.strategy i)]
    (s : G.strategy i) :
    ∃ t : G.strategy i, G.IsRationalizable i t ∧
      G.payoff (deviate σ i s) i ≤ G.payoff (deviate σ i t) i := by
  let u := fun a : G.strategy i => G.payoff (deviate σ i a) i
  obtain ⟨v, hle, hv⟩ := (Set.finite_range u).exists_le_maximal (Set.mem_range_self s)
  obtain ⟨t, rfl⟩ := hv.prop
  refine ⟨t, ?_, hle⟩
  -- A dominating action would improve on this maximal payoff at σ.
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih, ?_⟩
    rintro ⟨a, _, ha⟩
    have hlt : u t < u a := ha σ (fun j => hσ j n)
    exact hlt.not_ge (hv.2 (Set.mem_range_self a) hlt.le)

/-- If iterated strict elimination leaves a single profile and every player has
finitely many strategies, that profile is the unique pure Nash equilibrium.
Finite-strategy form of [MFoGT, Cor. 4.5.5]. -/
theorem dominance_solvable_unique_nash {G : StrategicGame N U} [∀ i, Finite (G.strategy i)]
    (hG : G.IsDominanceSolvable) : ∃! σ : G.Profile, IsNashEquilibrium G σ := by
  obtain ⟨σ, hσ, unique⟩ := hG
  refine ⟨σ, ?_, fun τ hτ => unique τ (fun j => hτ.isRationalizable j)⟩
  intro i s
  obtain ⟨t, ht, hle⟩ := exists_rationalizable_ge (G := G) (σ := σ) hσ i s
  have heq : deviate σ i t = σ := by
    apply unique
    intro j
    by_cases h : j = i
    · subst j
      rw [Profile.deviate_same]
      exact ht
    · rw [Profile.deviate_of_ne σ i t h]
      exact hσ j
  rwa [heq] at hle

end StrategicGame
