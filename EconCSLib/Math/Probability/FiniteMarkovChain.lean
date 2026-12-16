/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Exact finite absorbing Markov-chain computation

Reusable exact finite-chain algorithms. Nonterminal and terminal states have
explicit `Fin` encodings. Nonnegative rational rows sum to one, and terminal states
are absorbing. The structure does not assume absorption, so nonterminal states
need not be transient: a closed class of nonterminal states is a valid input.
This is a Markov specification, not an EFG history quotient: there is no
assertion that an arbitrary EFG endpoint contains enough memory.

`run` computes censored first-hit data by the transition rows.
`run_add` proves that `resume` preserves the first-hit times across a split horizon.
`admissible` checks a finite-step absorption bound. `solve` uses executable
rational determinants and Cramer's rule, returning an explicit error if the
bound fails. `det_ne_zero` shows that an admissible bound makes `1 - Q`
nonsingular, so `solve` never reports `SolveError.singular`. `autoCheck`
enumerates the full nonterminal domain at horizon `n+1`, and `autoSolve`
computes its exact bound before invoking that solver; it succeeds exactly when
`autoCheck` does. Analytic correctness is proved separately in
`FiniteMarkovChain.Semantics`, keeping this executable module free of measure
and integral dependencies.

## References

* [KS] J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960,
  Chapter III (absorbing chains, the fundamental matrix `(1 - Q)⁻¹`).
* [GS] C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd ed.,
  American Mathematical Society, 1997, Section 11.2.
-/

@[expose] public section

namespace FiniteMarkovChain

open Matrix
open scoped BigOperators

/-- A fixed finite chain with nonterminal block `Q`, terminal block `R`, and
state-dependent terminal reward. All fields are data except normalization. -/
structure Chain (n m : ℕ) where
  /-- Nonterminal-to-nonterminal probabilities. -/
  nonterminal : Matrix (Fin n) (Fin n) ℚ≥0
  /-- Nonterminal-to-terminal probabilities. -/
  terminal : Matrix (Fin n) (Fin m) ℚ≥0
  /-- Each complete nonterminal row is a probability distribution. -/
  normalized : ∀ i, (∑ j, nonterminal i j) + (∑ a, terminal i a) = 1
  /-- Payoff at each terminal state. -/
  reward : Fin m → ℚ

namespace Chain

variable {n m : ℕ} (C : Chain n m)

/-- Rational nonterminal matrix used in the linear systems. -/
def Q : Matrix (Fin n) (Fin n) ℚ := fun i j => C.nonterminal i j

/-- Rational terminal matrix used in the linear systems. -/
def R : Matrix (Fin n) (Fin m) ℚ := fun i a => C.terminal i a

/-- The actual normalized row, enumerating every nonterminal and terminal state. -/
def row (i : Fin n) : FiniteLaw (Fin n ⊕ Fin m) where
  atoms := (List.ofFn fun j => (Sum.inl j, C.nonterminal i j)) ++
    (List.ofFn fun a => (Sum.inr a, C.terminal i a))
  normalized := by
    simpa only [List.map_append, List.map_map, Function.comp_def, List.sum_append,
      List.sum_ofFn, List.map_ofFn] using C.normalized i

/-- The one-step kernel on all states. Terminal states stutter; nonterminal
states use their fixed transition row. -/
def step : (Fin n ⊕ Fin m) → FiniteLaw (Fin n ⊕ Fin m)
  | .inl i => C.row i
  | .inr a => FiniteLaw.pure (.inr a)

/-- A nonterminal state moves by its transition row. -/
@[simp] theorem step_inl (i : Fin n) : C.step (.inl i) = C.row i := rfl

/-- A terminal state is absorbing. -/
@[simp] theorem step_inr (a : Fin m) : C.step (.inr a) = FiniteLaw.pure (.inr a) := rfl

/-- Exact one-step expectation, separating the two matrix blocks. -/
theorem expectRat_row (i : Fin n) (f : (Fin n ⊕ Fin m) → ℚ) :
    (C.row i).expectRat f =
      (∑ j, C.Q i j * f (.inl j)) + ∑ a, C.R i a * f (.inr a) := by
  simp [row, FiniteLaw.expectRat, Q, R, Function.comp_def,
    List.map_ofFn, List.sum_ofFn]

/-- Nonnegative entries of the nonterminal block. -/
theorem Q_nonneg (i j : Fin n) : 0 ≤ C.Q i j := (C.nonterminal i j).property

/-- Nonnegative entries of the terminal block. -/
theorem R_nonneg (i : Fin n) (a : Fin m) : 0 ≤ C.R i a := (C.terminal i a).property

/-- Rational row normalization is inherited from the actual probability data. -/
theorem row_sum (i : Fin n) : (∑ j, C.Q i j) + (∑ a, C.R i a) = 1 := by
  dsimp [Q, R]
  exact_mod_cast C.normalized i

/-- A censored result is a still-active state or the first terminal state
and the number of preceding transitions between nonterminal states.
Hitting time is `r + 1`. -/
abbrev Result (n m : ℕ) := Fin n ⊕ (ℕ × Fin m)

/-- Retain a first hit while counting one additional earlier transition. -/
def delay : Result n m → Result n m
  | .inl i => .inl i
  | .inr (r, a) => .inr (r + 1, a)

/-- Execute at most `horizon` transitions from a nonterminal state. A result
`inl` means only that the horizon ended before a hit. -/
def run : ℕ → Fin n → FiniteLaw (Result n m)
  | 0, i => FiniteLaw.pure (.inl i)
  | horizon + 1, i => (C.row i).bind fun state => match state with
    | .inl j => (run horizon j).map delay
    | .inr a => FiniteLaw.pure (.inr (0, a))

/-- One more step of `run` is one step of the kernel `step`, then the shorter
run from a nonterminal successor or an immediate first hit. -/
theorem run_succ (horizon : ℕ) (i : Fin n) :
    C.run (horizon + 1) i = (C.step (.inl i)).bind fun state => match state with
      | .inl j => (C.run horizon j).map delay
      | .inr a => FiniteLaw.pure (.inr (0, a)) := rfl

/-- Continue an unfinished run for at most `more` steps. Retain the previous
first hit if one exists, and count new hits from the original start. -/
def resume (elapsed more : ℕ) : Result n m → FiniteLaw (Result n m)
  | .inl i => (C.run more i).map (Sum.map id fun p => (p.1 + elapsed, p.2))
  | .inr hit => FiniteLaw.pure (.inr hit)

/-- Splitting a horizon and resuming preserves the exact list of weighted
outcomes, including first-hit times. No absorption hypothesis is required. -/
theorem run_add (elapsed more : ℕ) (i : Fin n) :
    C.run (elapsed + more) i = (C.run elapsed i).bind (C.resume elapsed more) := by
  induction elapsed generalizing i with
  | zero =>
    simp only [Nat.zero_add, run, FiniteLaw.pure_bind, resume]
    have h : (Sum.map id (fun p : ℕ × Fin m => (p.1 + 0, p.2)) : Result n m → _) = id := by
      funext s
      cases s <;> rfl
    rw [h, FiniteLaw.map_id]
  | succ elapsed ih =>
    simp only [Nat.succ_add, run, FiniteLaw.bind_bind]
    apply congrArg ((C.row i).bind)
    funext s
    cases s with
    | inr a => simp [resume]
    | inl j =>
      dsimp only
      rw [ih, FiniteLaw.map_bind, FiniteLaw.bind_map]
      apply congrArg ((C.run elapsed j).bind)
      funext x
      cases x with
      | inr hit => simp [delay, resume, FiniteLaw.pure_map]
      | inl k =>
        simp only [Function.comp_apply, delay, resume, FiniteLaw.map_comp]
        apply congrArg ((C.run more k).map)
        funext s
        cases s <;> rfl

/-- First-hit coefficients: make `r` transitions between nonterminal states,
then one transition to a terminal state. -/
def hit (r : ℕ) : Matrix (Fin n) (Fin m) ℚ := C.Q ^ r * C.R

/-- Every nonterminal path coefficient is nonnegative. -/
theorem Q_pow_nonneg (r : ℕ) (i j : Fin n) : 0 ≤ (C.Q ^ r) i j :=
  Matrix.pow_apply_nonneg C.Q_nonneg r i j

/-- Every first-hit coefficient is nonnegative. -/
theorem hit_nonneg (r : ℕ) (i : Fin n) (a : Fin m) : 0 ≤ C.hit r i a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (C.Q_pow_nonneg r i j) (C.R_nonneg j a)

/-- The finite executor's complete censored first-hit law, tested against any
rational observable. The active term has not yet terminated; the sum records
each possible first-hit time separately. -/
theorem run_expect (horizon : ℕ) (i : Fin n)
    (active : Fin n → ℚ) (finished : ℕ → Fin m → ℚ) :
    (C.run horizon i).expectRat (Sum.elim active (fun x => finished x.1 x.2)) =
      (C.Q ^ horizon *ᵥ active) i +
        ∑ r ∈ Finset.range horizon, (C.hit r *ᵥ finished r) i := by
  induction horizon generalizing i finished with
  | zero => simp [run, FiniteLaw.expectRat_pure]
  | succ horizon ih =>
    simp only [run, FiniteLaw.expectRat_bind, C.expectRat_row,
      FiniteLaw.expectRat_map, FiniteLaw.expectRat_pure]
    have hdelay : (Sum.elim active (fun x => finished x.1 x.2)) ∘ delay =
        Sum.elim active (fun x => finished (x.1 + 1) x.2) := by
      funext x
      cases x with
      | inl j => rfl
      | inr pair => cases pair; rfl
    rw [hdelay]
    change (∑ j, C.Q i j *
      (C.run horizon j).expectRat
        (Sum.elim active (fun x => finished (x.1 + 1) x.2))) +
        ∑ a, C.R i a * finished 0 a = _
    have ihshift (j : Fin n) := ih j (fun r a => finished (r + 1) a)
    simp_rw [ihshift]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ j, C.Q i j * (C.Q ^ horizon *ᵥ active) j) =
        (C.Q ^ (horizon + 1) *ᵥ active) i := by
      change (C.Q *ᵥ (C.Q ^ horizon *ᵥ active)) i = _
      rw [Matrix.mulVec_mulVec, pow_succ']
    have hsum : (∑ j, C.Q i j *
        ∑ r ∈ Finset.range horizon, (C.hit r *ᵥ fun a => finished (r + 1) a) j) =
        ∑ r ∈ Finset.range horizon, (C.hit (r + 1) *ᵥ finished (r + 1)) i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      change (C.Q *ᵥ (C.hit r *ᵥ finished (r + 1))) i = _
      rw [Matrix.mulVec_mulVec]
      rw [show C.Q * C.hit r = C.hit (r + 1) by
        simp only [hit, pow_succ', Matrix.mul_assoc]]
    rw [hfirst, hsum]
    rw [Finset.sum_range_succ']
    simp only [hit, pow_zero, Matrix.one_mul]
    change _ + _ + (C.R *ᵥ finished 0) i = _
    ring

/-- Each first-hit coefficient is the probability of that concrete censored
execution result, once the horizon includes its hit time. -/
theorem run_firstHit (horizon r : ℕ) (hr : r < horizon) (i : Fin n) (a : Fin m) :
    (C.run horizon i).expectRat (fun result =>
      if result = Sum.inr (r, a) then 1 else 0) = C.hit r i a := by
  have heq : (fun result : Result n m => if result = Sum.inr (r, a) then (1 : ℚ) else 0) =
      Sum.elim (fun _ => 0) (fun x => if x.1 = r then if x.2 = a then 1 else 0 else 0) := by
    funext result
    cases result <;> simp [Prod.ext_iff, ite_and]
  rw [heq, C.run_expect horizon i (fun _ => 0)
    (fun s b => if s = r then if b = a then 1 else 0 else 0)]
  simp [Matrix.mulVec, dotProduct, Finset.mem_range, hr]

/-- The survival probability is the row sum of the nonterminal power. -/
theorem run_survival (horizon : ℕ) (i : Fin n) :
    (C.run horizon i).expectRat (Sum.elim (fun _ => 1) (fun _ => 0)) =
      ∑ j, (C.Q ^ horizon) i j := by
  simpa [Matrix.mulVec, dotProduct] using
    C.run_expect horizon i (fun _ => 1) (fun _ _ => 0)

/-- A checked `k`-step survival bound. The guaranteed absorption probability
is at least `1-c > 0` from every nonterminal state. -/
def admissible (k : ℕ) (c : ℚ) : Bool :=
  decide (0 < k ∧ 0 ≤ c ∧ c < 1 ∧ ∀ i, (∑ j, (C.Q ^ k) i j) ≤ c)

/-- The checker exposes exactly the finite rational inequalities it tests. -/
theorem admissible_iff (k : ℕ) (c : ℚ) :
    C.admissible k c = true ↔
      0 < k ∧ 0 ≤ c ∧ c < 1 ∧ ∀ i, (∑ j, (C.Q ^ k) i j) ≤ c := by
  simp [admissible]

/-- A vector fixed by the nonterminal block is fixed by all of its powers. -/
private theorem Q_pow_mulVec_of_fixed {x : Fin n → ℚ} (hx : C.Q *ᵥ x = x) (r : ℕ) :
    C.Q ^ r *ᵥ x = x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hx]

/-- Under an admissible bound the only vector fixed by the nonterminal block is
zero: at a coordinate of maximal absolute value, the `k`-step row sums contract
that value by the factor `c < 1`. -/
private theorem eq_zero_of_Q_mulVec_eq_self {k : ℕ} {c : ℚ}
    (h : C.admissible k c = true) {x : Fin n → ℚ} (hx : C.Q *ᵥ x = x) : x = 0 := by
  obtain ⟨_, _, hc1, hrows⟩ := (C.admissible_iff k c).mp h
  funext j
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |x i|
  have hle : |x i| ≤ c * |x i| := by
    calc |x i| = |(C.Q ^ k *ᵥ x) i| := by rw [C.Q_pow_mulVec_of_fixed hx k]
      _ = |∑ l, (C.Q ^ k) i l * x l| := rfl
      _ ≤ ∑ l, |(C.Q ^ k) i l * x l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l, (C.Q ^ k) i l * |x l| := Finset.sum_congr rfl fun l _ => by
        rw [abs_mul, abs_of_nonneg (C.Q_pow_nonneg k i l)]
      _ ≤ ∑ l, (C.Q ^ k) i l * |x i| := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hi l) (C.Q_pow_nonneg k i l)
      _ = (∑ l, (C.Q ^ k) i l) * |x i| := (Finset.sum_mul _ _ _).symm
      _ ≤ c * |x i| := mul_le_mul_of_nonneg_right (hrows i) (abs_nonneg _)
  have hi0 : |x i| ≤ 0 := by nlinarith [abs_nonneg (x i)]
  exact abs_nonpos_iff.mp ((hi j).trans hi0)

/-- An admissible absorption bound makes the Bellman matrix `1 - Q` nonsingular,
so the fundamental matrix `(1 - Q)⁻¹` exists [KS Ch. III]. The argument is
algebraic, so it is available without the analytic leaf. -/
theorem det_ne_zero {k : ℕ} {c : ℚ} (h : C.admissible k c = true) :
    (1 - C.Q).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx
  exact hx0 (C.eq_zero_of_Q_mulVec_eq_self h hx.symm)

/-- Failure is explicit and does not assign a fictitious zero solution. -/
inductive SolveError
  /-- The supplied `k`-step survival bound is not admissible. -/
  | absorptionBound
  /-- The linear solver found the Bellman matrix `1 - Q` singular. This is the
  fallback branch of `solve`, which `solve_ne_singular` proves unreachable. -/
  | singular
  deriving DecidableEq, Repr

/-- Exact Cramer solving on the finite rational matrix, with a singularity
test before dividing. No inverse matrix or solution is supplied by a caller. -/
def solveLinear (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    Option (Fin n → ℚ) :=
  if A.det = 0 then none else some (A.det⁻¹ • A.cramer b)

/-- At a nonsingular matrix, the actual returned vector satisfies the system. -/
theorem solveLinear_spec (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ)
    (hA : A.det ≠ 0) :
    ∃ x, solveLinear A b = some x ∧ A *ᵥ x = b := by
  refine ⟨A.det⁻¹ • A.cramer b, by simp [solveLinear, hA], ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]

/-- The computed nonsingular solution is unique. -/
theorem solveLinear_unique (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0)
    {x y : Fin n → ℚ} (hx : A *ᵥ x = A *ᵥ y) : x = y :=
  (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))) hx

/-- Expected terminal reward at a state, read from a successful `solve` or
`autoSolve` result. At a terminal state this is the terminal reward. -/
def expectedReward (solution : ((Fin n ⊕ Fin m) → ℚ) × ((Fin n ⊕ Fin m) → ℚ))
    (state : Fin n ⊕ Fin m) : ℚ :=
  solution.1 state

/-- Expected number of transitions until absorption in a successful solver
result. A terminal start takes zero transitions. -/
def expectedDuration (solution : ((Fin n ⊕ Fin m) → ℚ) × ((Fin n ⊕ Fin m) → ℚ))
    (state : Fin n ⊕ Fin m) : ℚ :=
  solution.2 state

/-- Solve both Bellman systems `(1 - Q) v = R g` and `(1 - Q) t = 1` for the
expected terminal reward and absorption time [KS Ch. III], [GS §11.2],
extending the returned vectors by `v=g` and `t=0` at terminal states.

The linear solver evaluates determinants by Cramer's rule, whose cost grows
factorially with `n`; it is meant for small exact models. -/
def solve (k : ℕ) (c : ℚ) :
    Except SolveError (((Fin n ⊕ Fin m) → ℚ) × ((Fin n ⊕ Fin m) → ℚ)) :=
  if C.admissible k c then
    match solveLinear (1 - C.Q) (C.R *ᵥ C.reward),
      solveLinear (1 - C.Q) (fun _ => 1) with
    | some v, some t => .ok (Sum.elim v C.reward, Sum.elim t (fun _ => 0))
    | _, _ => .error .singular
  else .error .absorptionBound

/-- Starting at a terminal state pays its reward immediately. This holds for
any successful result, including one obtained with the automatic bound. -/
theorem solve_terminal {k : ℕ} {c : ℚ} {s}
    (hs : C.solve k c = .ok s) (a : Fin m) :
    (expectedReward s (.inr a), expectedDuration s (.inr a)) = (C.reward a, 0) := by
  unfold solve at hs
  split at hs
  · split at hs
    · cases hs
      rfl
    · contradiction
  · contradiction

/-- Under an admissible bound `solve` succeeds. Its vectors on nonterminal
states are the unique solutions of the reward and duration Bellman systems. -/
theorem solve_spec {k : ℕ} {c : ℚ} (h : C.admissible k c = true) :
    ∃ v t : Fin n → ℚ,
      C.solve k c = .ok (Sum.elim v C.reward, Sum.elim t (fun _ => 0)) ∧
      (1 - C.Q) *ᵥ v = C.R *ᵥ C.reward ∧ (1 - C.Q) *ᵥ t = (fun _ => 1) ∧
      (∀ x, (1 - C.Q) *ᵥ x = C.R *ᵥ C.reward → x = v) ∧
      (∀ x, (1 - C.Q) *ᵥ x = (fun _ => 1) → x = t) := by
  have hd := C.det_ne_zero h
  obtain ⟨v, hv, ev⟩ := solveLinear_spec (1 - C.Q) (C.R *ᵥ C.reward) hd
  obtain ⟨t, ht, et⟩ := solveLinear_spec (1 - C.Q) (fun _ => 1) hd
  exact ⟨v, t, by simp [solve, h, hv, ht], ev, et,
    fun x hx => solveLinear_unique _ hd (hx.trans ev.symm),
    fun x hx => solveLinear_unique _ hd (hx.trans et.symm)⟩

/-- Under an admissible bound, any solutions of the two Bellman systems are
exactly what `solve` returns. Concrete results can therefore be proved by
checking linear equations instead of evaluating determinants. -/
theorem solve_eq_ok_of_bellman {k : ℕ} {c : ℚ} (h : C.admissible k c = true)
    {v t : Fin n → ℚ} (hv : (1 - C.Q) *ᵥ v = C.R *ᵥ C.reward)
    (ht : (1 - C.Q) *ᵥ t = fun _ => 1) :
    C.solve k c = .ok (Sum.elim v C.reward, Sum.elim t fun _ => 0) := by
  obtain ⟨v', t', hs, _, _, uv, ut⟩ := C.solve_spec h
  rw [hs, uv v hv, ut t ht]

/-- `solve` never reports a singular system: a failed bound is rejected first,
and an admissible bound makes both systems solvable. -/
theorem solve_ne_singular (k : ℕ) (c : ℚ) : C.solve k c ≠ .error .singular := by
  cases h : C.admissible k c with
  | false => simp [solve, h]
  | true =>
    obtain ⟨_, _, hs, _⟩ := C.solve_spec h
    simp [hs]

/-- Exact unfinished probability, identified with the finite executor by
`run_survival`. No nonterminal state is removed from the supplied domain. -/
def survival (horizon : ℕ) (i : Fin n) : ℚ := ∑ j, (C.Q ^ horizon) i j

/-- A nonterminal start is unfinished at time zero. -/
theorem survival_zero (i : Fin n) : C.survival 0 i = 1 := by
  simp [survival, Matrix.one_apply]

/-- Survival evolves by the nonterminal transition matrix. -/
theorem survival_succ (horizon : ℕ) (i : Fin n) :
    C.survival (horizon + 1) i = ∑ j, C.Q i j * C.survival horizon j := by
  simp only [survival, pow_succ', Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Unfinished probabilities are nonnegative. -/
theorem survival_nonneg (horizon : ℕ) (i : Fin n) : 0 ≤ C.survival horizon i :=
  Finset.sum_nonneg fun j _ => C.Q_pow_nonneg horizon i j

/-- Normalized nonnegative rows keep every survival probability at most one. -/
theorem survival_le_one (horizon : ℕ) (i : Fin n) : C.survival horizon i ≤ 1 := by
  induction horizon generalizing i with
  | zero => simp [C.survival_zero]
  | succ horizon ih =>
    rw [C.survival_succ]
    calc
      _ ≤ ∑ j, C.Q i j * 1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (C.Q_nonneg i j)
      _ ≤ 1 := by
        simp only [mul_one]
        have := C.row_sum i
        have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => C.R_nonneg i a)
        linarith

/-- Increasing the execution horizon cannot increase unfinished mass. -/
theorem survival_antitone (i : Fin n) : Antitone (fun horizon => C.survival horizon i) := by
  have hstep (horizon : ℕ) : ∀ i, C.survival (horizon + 1) i ≤ C.survival horizon i := by
    induction horizon with
    | zero => intro i; simpa [C.survival_zero] using C.survival_le_one 1 i
    | succ horizon ih =>
      intro i
      rw [C.survival_succ, C.survival_succ horizon]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (C.Q_nonneg i j)
  exact antitone_nat_of_succ_le fun horizon => hstep horizon i

private theorem survival_deficit (horizon : ℕ) (i : Fin n) :
    1 - C.survival (horizon + 1) i =
      (∑ a, C.R i a) + ∑ j, C.Q i j * (1 - C.survival horizon j) := by
  rw [C.survival_succ]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith [C.row_sum i]

/-- Positive finite-step termination means a positive immediate exit or a
positive nonterminal edge to a state that can terminate in the remaining steps. -/
theorem survival_succ_lt_one_iff (horizon : ℕ) (i : Fin n) :
    C.survival (horizon + 1) i < 1 ↔
      (∃ a, 0 < C.R i a) ∨ ∃ j, 0 < C.Q i j ∧ C.survival horizon j < 1 := by
  have hr := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => C.R_nonneg i a)
  have hq (j : Fin n) : 0 ≤ C.Q i j * (1 - C.survival horizon j) :=
    mul_nonneg (C.Q_nonneg i j) (sub_nonneg.mpr (C.survival_le_one horizon j))
  have hadd : 0 < (∑ a, C.R i a) + ∑ j, C.Q i j * (1 - C.survival horizon j) ↔
      0 < ∑ a, C.R i a ∨ 0 < ∑ j, C.Q i j * (1 - C.survival horizon j) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hq j
    constructor
    · intro h; by_cases h' : 0 < ∑ a, C.R i a
      · exact Or.inl h'
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> linarith
  rw [← sub_pos, C.survival_deficit,
    hadd,
    Finset.sum_pos_iff_of_nonneg (fun a _ => C.R_nonneg i a),
    Finset.sum_pos_iff_of_nonneg (fun j _ => hq j)]
  simp only [Finset.mem_univ, true_and]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [mul_pos_iff]
  have := C.Q_nonneg i j
  simp only [sub_pos]
  constructor
  · rintro (h | h)
    · exact h
    · linarith [h.1]
  · exact Or.inl

-- Finite reachability sets provide the path-shortening argument without a
-- separate graph representation. Their recurrence is the positive-edge law above.
private def finishWithin (horizon : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => C.survival horizon i < 1

private theorem mem_finishWithin (horizon : ℕ) (i : Fin n) :
    i ∈ C.finishWithin horizon ↔ C.survival horizon i < 1 := by
  simp [finishWithin]

private theorem finishWithin_mono : Monotone C.finishWithin := by
  intro h k hle i hi
  rw [C.mem_finishWithin] at hi ⊢
  exact (C.survival_antitone i hle).trans_lt hi

private theorem finishWithin_step {h k : ℕ}
    (heq : C.finishWithin h = C.finishWithin k) :
    C.finishWithin (h + 1) = C.finishWithin (k + 1) := by
  ext i
  simp only [C.mem_finishWithin, C.survival_succ_lt_one_iff]
  simp_rw [← C.mem_finishWithin, heq]

private theorem finishWithin_stable (horizon : ℕ) (hle : n ≤ horizon) :
    C.finishWithin horizon = C.finishWithin n := by
  have hc : (C.finishWithin horizon).card = (C.finishWithin n).card := by
    apply Nat.stabilises_of_monotone (Finset.card_mono.comp C.finishWithin_mono)
      (fun k => by simpa using Finset.card_le_univ (C.finishWithin k)) _ hle
    intro k heq
    have hsets := Finset.eq_of_subset_of_card_le (C.finishWithin_mono (Nat.le_succ k))
      heq.ge
    exact congrArg Finset.card (C.finishWithin_step hsets)
  exact (Finset.eq_of_subset_of_card_le (C.finishWithin_mono hle) hc.le).symm

/-- Finite-dimensional completeness: any positive-probability terminal route
can be witnessed within `n` steps. The increasing reachable sets stabilize
after at most `n` strict cardinality increases, including when `n = 0`. -/
theorem finite_horizon_complete (i : Fin n) :
    (∃ horizon, C.survival horizon i < 1) ↔ C.survival n i < 1 := by
  constructor
  · rintro ⟨horizon, hh⟩
    by_cases hle : horizon ≤ n
    · exact (C.survival_antitone i hle).trans_lt hh
    · have heq := C.finishWithin_stable horizon (Nat.le_of_not_ge hle)
      rw [← C.mem_finishWithin, ← heq, C.mem_finishWithin]
      exact hh
  · exact fun h => ⟨n, h⟩

/-- Automatically compute the maximum of zero and all `(n+1)`-step survival
rows using the explicit `Fin n` enumeration. An empty nonterminal domain gives
zero. -/
def autoBound : ℚ≥0 :=
  Finset.univ.sup fun i => ⟨C.survival (n + 1) i, C.survival_nonneg (n + 1) i⟩

/-- Each nonterminal row is below the computed common survival bound. -/
theorem survival_le_autoBound (i : Fin n) : C.survival (n + 1) i ≤ (C.autoBound : ℚ) := by
  exact show (⟨C.survival (n + 1) i, C.survival_nonneg (n + 1) i⟩ : ℚ≥0) ≤
      C.autoBound from
    Finset.le_sup (f := fun j =>
      (⟨C.survival (n + 1) j, C.survival_nonneg (n + 1) j⟩ : ℚ≥0)) (Finset.mem_univ i)

/-- The computed bound is nonnegative and at most one, including the empty case. -/
theorem autoBound_bounds : 0 ≤ (C.autoBound : ℚ) ∧ C.autoBound ≤ 1 := by
  refine ⟨C.autoBound.property, Finset.sup_le fun i _ => ?_⟩
  exact show C.survival (n + 1) i ≤ 1 from C.survival_le_one (n + 1) i

/-- Exact automatic absorption test on every supplied nonterminal state. -/
def autoCheck : Bool := C.admissible (n + 1) C.autoBound

/-- The automatic test is exactly positivity of a finite terminal route from
every state. This theorem supplies its finite-dimensional completeness argument. -/
theorem autoCheck_iff_reaches :
    C.autoCheck = true ↔ ∀ i, ∃ horizon, C.survival horizon i < 1 := by
  constructor
  · intro h i
    obtain ⟨_, _, hc, hrows⟩ := (C.admissible_iff _ _).mp h
    exact ⟨n + 1, (hrows i).trans_lt hc⟩
  · intro h
    apply (C.admissible_iff _ _).mpr
    refine ⟨Nat.zero_lt_succ n, C.autoBound_bounds.1, ?_, C.survival_le_autoBound⟩
    change C.autoBound < 1
    apply (Finset.sup_lt_iff (show (⊥ : ℚ≥0) < 1 from zero_lt_one)).mpr
    intro i _
    exact (C.survival_antitone i (Nat.le_succ n)).trans_lt
      ((C.finite_horizon_complete i).mp (h i))

/-- A rejected full-domain test exhibits a state whose unfinished probability
stays exactly one forever. It does not say that every state fails to absorb. -/
theorem autoCheck_failure (h : C.autoCheck = false) :
    ∃ i : Fin n, ∀ horizon, C.survival horizon i = 1 := by
  have hn : ¬ ∀ i, ∃ horizon, C.survival horizon i < 1 := by
    intro hr
    have := C.autoCheck_iff_reaches.mpr hr
    simp [h] at this
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, fun horizon => (C.survival_le_one horizon i).antisymm (hi horizon)⟩

/-- Compute the certificate and invoke `solve` with it.
No absorption proof, block bound, candidate solution or rate is supplied. -/
def autoSolve :
    Except SolveError (((Fin n ⊕ Fin m) → ℚ) × ((Fin n ⊕ Fin m) → ℚ)) :=
  C.solve (n + 1) C.autoBound

/-- Any valid survival bound gives the same result as automatic solving.
The bound only controls admission to the two fixed Bellman systems. -/
theorem solve_eq_autoSolve_of_admissible {k : ℕ} {c : ℚ}
    (h : C.admissible k c = true) : C.solve k c = C.autoSolve := by
  obtain ⟨_, _, hc, hrows⟩ := (C.admissible_iff k c).mp h
  have ha : C.autoCheck = true :=
    C.autoCheck_iff_reaches.mpr fun i => ⟨k, (hrows i).trans_lt hc⟩
  unfold autoCheck at ha
  simp only [autoSolve, solve, h, ha, ↓reduceIte]

/-- A failed automatic check returns the explicit bound error. -/
theorem autoSolve_of_rejected (h : C.autoCheck = false) :
    C.autoSolve = .error .absorptionBound := by
  change C.admissible (n + 1) C.autoBound = false at h
  simp [autoSolve, solve, h]

/-- Automatic solving never reports a singular system. -/
theorem autoSolve_ne_singular : C.autoSolve ≠ .error .singular :=
  C.solve_ne_singular _ _

/-- The automatic certificate makes the rational Bellman matrix nonsingular. -/
theorem autoCheck_det_ne_zero (h : C.autoCheck = true) : (1 - C.Q).det ≠ 0 :=
  C.det_ne_zero h

/-- Automatic solving succeeds exactly when the automatic check passes. -/
theorem exists_autoSolve_eq_ok_iff : (∃ s, C.autoSolve = .ok s) ↔ C.autoCheck = true := by
  constructor
  · rintro ⟨s, hs⟩
    by_contra h
    rw [C.autoSolve_of_rejected (Bool.eq_false_iff.mpr h)] at hs
    cases hs
  · intro h
    obtain ⟨_, _, hs, _⟩ := C.solve_spec h
    exact ⟨_, hs⟩

/-- Under the automatic check, solving succeeds and a terminal start returns
its terminal reward and zero duration. -/
theorem autoSolve_terminal (h : C.autoCheck = true) (a : Fin m) :
    C.autoSolve.map (fun vt => (vt.1 (.inr a), vt.2 (.inr a))) = .ok (C.reward a, 0) := by
  obtain ⟨s, hs⟩ := C.exists_autoSolve_eq_ok_iff.mpr h
  rw [hs]
  exact congrArg Except.ok (C.solve_terminal hs a)

/-- Under the automatic check, any solutions of the two Bellman systems are
exactly what `autoSolve` returns. -/
theorem autoSolve_eq_ok_of_bellman (h : C.autoCheck = true) {v t : Fin n → ℚ}
    (hv : (1 - C.Q) *ᵥ v = C.R *ᵥ C.reward) (ht : (1 - C.Q) *ᵥ t = fun _ => 1) :
    C.autoSolve = .ok (Sum.elim v C.reward, Sum.elim t fun _ => 0) :=
  C.solve_eq_ok_of_bellman (k := n + 1) (c := C.autoBound) h hv ht

end Chain


end FiniteMarkovChain
