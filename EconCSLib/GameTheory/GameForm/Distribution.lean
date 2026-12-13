/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.Law

/-!
# Realization up to equality in distribution

A law with two identical half-weight outcomes and the corresponding point mass
have the same expectations. They need not satisfy the structural equality in
`LawGameForm.RealizesVia`. The weaker relation `RealizesInDistribution` composes
and transports Nash equilibrium for expected rational payoffs when every
target deviation has a matching source deviation. Arbitrary functions on
sparse lists can distinguish equivalent laws, so the exact API remains useful.
-/

@[expose] public section

namespace LawGameForm

variable {N : Type*} {G H K : LawGameForm N}

/-- The target law agrees in distribution with the pushforward of the source law. -/
def RealizesInDistribution (G H : LawGameForm N) (f : G.Outcome → H.Outcome)
    (s : G.Profile) (t : H.Profile) : Prop :=
  ((G.outcomeLaw s).map f).Equivalent (H.outcomeLaw t)

variable {s : G.Profile} {t : H.Profile} {f : G.Outcome → H.Outcome}

/-- Exact realization also preserves the distribution. -/
theorem RealizesVia.inDistribution (h : G.RealizesVia H f s t) :
    G.RealizesInDistribution H f s t :=
  FiniteLaw.Equivalent.of_eq h

/-- Every profile realizes its own distribution. -/
theorem RealizesInDistribution.refl (s : G.Profile) :
    G.RealizesInDistribution G id s s :=
  (RealizesVia.refl s).inDistribution

/-- Composing outcome maps preserves realization in distribution. -/
theorem RealizesInDistribution.trans {u : K.Profile} {g : H.Outcome → K.Outcome}
    (h : G.RealizesInDistribution H f s t) (k : H.RealizesInDistribution K g t u) :
    G.RealizesInDistribution K (g ∘ f) s u := by
  unfold RealizesInDistribution at h k ⊢
  rw [← FiniteLaw.map_comp]
  exact (h.map g).trans k

/-- A complete family of rational payoff tests characterizes realization in
distribution. The outcome spaces need no decidable equality or enumeration. -/
theorem realizesInDistribution_iff_expectRat :
    G.RealizesInDistribution H f s t ↔
      ∀ v : H.Outcome → ℚ, (G.outcomeLaw s).expectRat (v ∘ f) =
        (H.outcomeLaw t).expectRat v := by
  simp only [RealizesInDistribution, FiniteLaw.equivalent_iff_expectRat,
    FiniteLaw.expectRat_map]

/-- Transfer Nash equilibrium for expected payoffs. Only the given profile and
its unilateral deviations need matching distributions. A target strategy can
be represented by different source strategies at different profiles. -/
theorem IsNash.map_of_realizesInDistribution [DecidableEq N]
    (v : H.Outcome → N → ℚ) (h : G.RealizesInDistribution H f s t)
    (cover : ∀ (i : N) (b : H.Strategy i), ∃ a : G.Strategy i,
      G.RealizesInDistribution H f (G.deviate s i a) (H.deviate t i b))
    (hn : G.IsNash (fun law i => law.expectRat (fun x => v (f x) i)) s) :
    H.IsNash (fun law i => law.expectRat (fun y => v y i)) t := by
  intro i b
  obtain ⟨a, ha⟩ := cover i b
  change (H.outcomeLaw (H.deviate t i b)).expectRat (fun y => v y i) ≤
    (H.outcomeLaw t).expectRat (fun y => v y i)
  rw [← realizesInDistribution_iff_expectRat.mp ha, ← realizesInDistribution_iff_expectRat.mp h]
  exact hn i a

end LawGameForm
