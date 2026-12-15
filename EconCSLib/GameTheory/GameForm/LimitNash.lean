/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.IndexedContinuation
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limit Nash on declared roots

Pointwise convergence for each unilateral deviation at each declared root
suffices to pass exact finite Nash inequalities to the limit. Choosing the
incumbent strategy as the deviation gives convergence of the incumbent payoff.
A common error bound on declared roots tending to zero gives a convenient
stronger certificate.

`IndexedContinuationGameForm` is representation-neutral and cannot certify
whether its root predicate is a lawful subgame system. Consequently no
standard-SPE claim is made here and no unconditional finite-to-infinite
implication is asserted. The argument is a single-profile analogue of the
limit argument of Fudenberg and Levine [FL83]. For finite-horizon truncations,
their continuity at infinity bounds payoff differences uniformly over all
plays and profiles, so it implies the uniform certificate here with the
continuity modulus as error. Their theorem concerns limits of
`ε`-subgame-perfect equilibria; this module assumes exact Nash on declared
roots at every index.

## References

* [FL83] D. Fudenberg and D. Levine, Subgame-perfect equilibria of finite- and
  infinite-horizon games, *Journal of Economic Theory* 31 (1983), 251–268.
-/

@[expose] public section

open Filter

namespace IndexedContinuationGameForm

universe uN

variable {N : Type uN}

/-- Nash optimality on every declared root, stated directly for a real-valued
continuation payoff functional.

This is useful when finite and infinite evaluators have different outcome
representations but share roots and strategies. Interpreting this predicate
as standard SPE requires a complete system of lawful subgame roots, including
the whole game, with payoffs that represent the corresponding continuations. -/
def IsNashOnRootsForPayoff [DecidableEq N]
    (G : IndexedContinuationGameForm N)
    (payoff : G.Root → G.Profile → N → ℝ)
    (profile : G.Profile) : Prop :=
  ∀ root, G.IsDeclaredRoot root →
    ∀ i deviation,
      payoff root (Function.update profile i deviation) i ≤
        payoff root profile i

/-- A payoff obtained by evaluating an indexed outcome recovers the
ordinary Nash predicate at that index. Other payoff sequences must supply
their own link to the intended evaluator. -/
theorem isNashOnRootsAt_iff_forPayoff [DecidableEq N]
    (G : IndexedContinuationGameForm N)
    (utility : G.Root → G.Outcome → N → ℝ)
    (horizon : G.Horizon) (profile : G.Profile) :
    G.IsNashOnRootsAt utility horizon profile ↔
      G.IsNashOnRootsForPayoff
        (fun root s => utility root (G.outcome horizon root s)) profile :=
  Iff.rfl

/-- Pointwise convergence on declared roots preserves Nash. A player can keep the
incumbent strategy, so the convergence premise also covers the candidate profile. -/
theorem isNashOnRootsForInfinitePayoff_of_tendsto
    [DecidableEq N]
    (G : IndexedContinuationGameForm N)
    (finitePayoff : ℕ → G.Root → G.Profile → N → ℝ)
    (infinitePayoff : G.Root → G.Profile → N → ℝ)
    (profile : G.Profile)
    (hlim : ∀ root, G.IsDeclaredRoot root → ∀ i deviation,
      Tendsto (fun n => finitePayoff n root (Function.update profile i deviation) i)
        atTop (nhds (infinitePayoff root (Function.update profile i deviation) i)))
    (hfinite : ∀ n, G.IsNashOnRootsForPayoff (finitePayoff n) profile) :
    G.IsNashOnRootsForPayoff infinitePayoff profile := by
  intro root hroot i deviation
  have hbase := hlim root hroot i (profile i)
  simp only [Function.update_eq_self] at hbase
  exact le_of_tendsto_of_tendsto' (hlim root hroot i deviation) hbase
    (fun n => hfinite n root hroot i deviation)

/-- A uniform error certificate over every declared root, player, and
unilateral deviation from one candidate profile. Deviating to the incumbent
strategy covers the candidate's own payoff. -/
def UniformDeviationConvergenceAt [DecidableEq N]
    (G : IndexedContinuationGameForm N)
    (finitePayoff : ℕ → G.Root → G.Profile → N → ℝ)
    (infinitePayoff : G.Root → G.Profile → N → ℝ)
    (profile : G.Profile)
    (error : ℕ → ℝ) : Prop :=
  Tendsto error atTop (nhds 0) ∧
  ∀ n root, G.IsDeclaredRoot root → ∀ i deviation,
    |finitePayoff n root (Function.update profile i deviation) i -
        infinitePayoff root (Function.update profile i deviation) i| ≤ error n

private lemma tendsto_of_abs_sub_le_error {payoff error : ℕ → ℝ} {value : ℝ}
    (herror : Tendsto error atTop (nhds 0))
    (hbound : ∀ n, |payoff n - value| ≤ error n) :
    Tendsto payoff atTop (nhds value) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by simpa [Real.dist_eq] using hbound n) herror

/-- Exact finite-index Nash on declared roots passes to the infinite payoff
when approximation errors vanish uniformly over declared roots, players, and
unilateral deviations. -/
theorem isNashOnRootsForInfinitePayoff_of_uniformDeviationConvergence
    [DecidableEq N]
    (G : IndexedContinuationGameForm N)
    (finitePayoff : ℕ → G.Root → G.Profile → N → ℝ)
    (infinitePayoff : G.Root → G.Profile → N → ℝ)
    (profile : G.Profile)
    (error : ℕ → ℝ)
    (huniform :
      G.UniformDeviationConvergenceAt
        finitePayoff infinitePayoff profile error)
    (hfinite :
      ∀ n, G.IsNashOnRootsForPayoff (finitePayoff n) profile) :
    G.IsNashOnRootsForPayoff infinitePayoff profile := by
  refine G.isNashOnRootsForInfinitePayoff_of_tendsto finitePayoff infinitePayoff profile
    ?_ hfinite
  intro root hroot i deviation
  exact tendsto_of_abs_sub_le_error huniform.1
    (fun n => huniform.2 n root hroot i deviation)

end IndexedContinuationGameForm
