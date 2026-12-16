/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib
import Lean.Elab.Command

/-!
# Public finite-chain clients

Exercise the executable chain API using only the stable aggregate. Keep the
analytic leaf, optional measure bridge and worked examples out of this import.
-/

open FiniteMarkovChain

run_cmd do
  let env ← Lean.getEnv
  for entry in env.header.modules do
    if entry.module == `EconCSLib.Math.Probability.FiniteLaw.Measure ||
       entry.module == `EconCSLib.Math.Probability.FiniteMarkovChain.Semantics ||
       (`EconCSLib.Examples).isPrefixOf entry.module then
      throwError "Unexpected import: {entry.module}"

variable {n m : ℕ} (C : Chain n m)

-- Both solvers keep the same product, with reward first and duration second.
private abbrev Solution (n m : ℕ) := ((Fin n ⊕ Fin m) → ℚ) × ((Fin n ⊕ Fin m) → ℚ)

example : Chain n m → ℕ → ℚ → Except Chain.SolveError (Solution n m) := @Chain.solve n m
example : Chain n m → Except Chain.SolveError (Solution n m) := @Chain.autoSolve n m
example : Solution n m → (Fin n ⊕ Fin m) → ℚ := @Chain.expectedReward n m
example : Solution n m → (Fin n ⊕ Fin m) → ℚ := @Chain.expectedDuration n m
example (s : Solution n m) (x : Fin n ⊕ Fin m) :
    (Chain.expectedReward s x, Chain.expectedDuration s x) = (s.1 x, s.2 x) := rfl

-- A scheduler can resume twice with the accumulated elapsed time.
example (a b c : ℕ) (i : Fin n) :
    ((C.run a i).bind (C.resume a b)).bind (C.resume (a + b) c) =
      C.run (a + (b + c)) i := by
  rw [← C.run_add, ← C.run_add, Nat.add_assoc]

-- A payoff client need only observe the resulting finite law.
example (a b : ℕ) (i : Fin n)
    (f : Chain.Result n m → ℚ) :
    (C.run (a + b) i).expectRat f =
      (C.run a i).expectRat (fun s => (C.resume a b s).expectRat f) := by
  rw [C.run_add, FiniteLaw.expectRat_bind]

-- A one-step exit exercises both named readings with only the root import.
private def exitNow : Chain 1 1 where
  nonterminal _ _ := 0
  terminal _ _ := 1
  normalized := by intro i; simp
  reward _ := -4

#guard exitNow.autoSolve.map (fun s =>
  (Chain.expectedReward s (.inl 0), Chain.expectedDuration s (.inl 0))) = .ok (-4, 1)

-- The entire pair of functions is independent of which valid bound is used.
example {k l : ℕ} {c d : ℚ} (hk : C.admissible k c = true) (hl : C.admissible l d = true) :
    C.solve k c = C.solve l d :=
  (C.solve_eq_autoSolve_of_admissible hk).trans (C.solve_eq_autoSolve_of_admissible hl).symm

-- No separate autoCheck hypothesis or analytic import is needed at a terminal start.
example {s : Solution n m} (hs : C.autoSolve = .ok s) (a : Fin m) :
    (Chain.expectedReward s (.inr a), Chain.expectedDuration s (.inr a)) = (C.reward a, 0) :=
  C.solve_terminal hs a
