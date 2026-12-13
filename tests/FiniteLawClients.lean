/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib
import Lean.Elab.Command

/-!
# Public finite-law clients

Exercise the stable entry point from strategic games, state-dependent actions,
and observations of heterogeneous plans. Keep the analytic bridge opt-in.
-/

namespace FiniteLawClients

run_cmd do
  let env ← Lean.getEnv
  if env.header.modules.any (·.module == `EconCSLib.Math.Probability.FiniteLaw.Measure) then
    throwError "The stable root unexpectedly imported FiniteLaw.Measure"

section Strategic

variable {N U : Type*} [Field U] [ordU : LinearOrder U] [IsStrictOrderedRing U]
  (G : StrategicGame N U)
  [∀ i, Fintype (G.strategy i)] [∀ i, DecidableEq (G.strategy i)]

private def asMixed (laws : (i : N) → FiniteLaw (G.strategy i)) : G.MixedProfile :=
  fun i => ⟨fun a => ((laws i).mass a : U), fun _ => NNRat.cast_nonneg _, by
    rw [← NNRat.cast_sum, FiniteLaw.sum_mass, NNRat.cast_one]⟩

-- The product weights can also be used with arbitrary real payoffs.
-- Only the probabilities come from finite rational data.
example [Fintype N] [ord : LinearOrder N] (laws : (i : N) → FiniteLaw (G.strategy i)) (i : N) :
    (∑ σ : G.Profile, ((FiniteLaw.fintypePi laws).mass σ : U) * G.payoff σ i) =
      G.expectedPayoff (asMixed G laws) i := by
  simp only [FiniteLaw.fintypePi_mass, NNRat.cast_prod]
  rfl

-- On rational payoffs the executable evaluator gives the same result directly.
example [Fintype N] [ord : LinearOrder N] (G : StrategicGame N ℚ)
    [∀ i, Fintype (G.strategy i)] [∀ i, DecidableEq (G.strategy i)]
    (laws : (i : N) → FiniteLaw (G.strategy i)) (i : N) :
    (FiniteLaw.fintypePi laws).expectRat (fun σ => G.payoff σ i) =
      G.expectedPayoff (asMixed G laws) i :=
  FiniteLaw.expectRat_fintypePi laws (fun σ => G.payoff σ i)

end Strategic

section Extensive

variable {N U : Type*} (G : ExtensiveGame N U)

-- Keep the action indexed by its source state. Even when several actions
-- share a successor, conditioning can retain the actual action taken.
example (s : G.State) (prior : FiniteLaw (G.Action s))
    {Signal : Type*} [DecidableEq Signal] (observe : G.State → Signal)
    (fallback : Signal → FiniteLaw (G.Action s))
    {Result : Type*} (next : Signal → G.Action s → FiniteLaw Result) :
    let signal := observe ∘ G.next s
    ((prior.map signal).bind fun y =>
      ((prior.conditionOnFiber signal y).getD (fallback y)).bind (next y)).Equivalent
      (prior.bind fun a => next (signal a) a) :=
  prior.bind_conditionOnFiber (observe ∘ G.next s) fallback next

end Extensive

-- A represented plan may be a function on an infinite history type.
-- Equality is tested only on the observed Boolean.
example {I : Type*} [Fintype I] [ord : LinearOrder I] {H : I → Type*}
    (plans : (i : I) → FiniteLaw (H i → Bool)) (i : I) (h : H i) (b : Bool) :
    Option.Rel FiniteLaw.Equivalent
      ((FiniteLaw.fintypePi plans).conditionOnFiber (fun σ => σ i h) b)
      (((plans i).conditionOnFiber (fun f => f h) b).map fun posterior =>
        FiniteLaw.fintypePi (Function.update plans i posterior)) :=
  FiniteLaw.fintypePi_conditionOnFiber plans i (fun f => f h) b

example {α β : Type*} [DecidableEq β] {p q : FiniteLaw α}
    (he : p.Equivalent q) (observe : α → β) (b : β) :
    Option.Rel FiniteLaw.Equivalent
      (p.conditionOnFiber observe b) (q.conditionOnFiber observe b) :=
  he.conditionOnFiber observe b

-- The reachability premise supplied by a history evaluator gives an actual
-- posterior without requiring equality on the hidden plan.
example {Plan Signal : Type*} [DecidableEq Signal] (p : FiniteLaw Plan)
    (observe : Plan → Signal) (y : Signal) (hy : (p.map observe).HasPositiveAtom y) :
    ∃ post, p.conditionOnFiber observe y = some post := by
  rw [← Option.ne_none_iff_exists', Ne, FiniteLaw.conditionOnFiber_eq_none_iff]
  exact (p.fiberPossible_iff_hasPositiveAtom observe y).mpr hy

end FiniteLawClients
