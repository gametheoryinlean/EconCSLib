/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.DiscountedPathUtility
public import Mathlib.Tactic.NormNum

/-!
# Discounted rewards after termination

A deterministic arena moves from `false` to the terminal state `true`, which
pays one per period with discount one half. The absorbed state is repeated, so
the terminal reward is paid at every later period. The last example bounds the
error of a finite center against every later horizon.
-/

@[expose] public section

namespace Examples.DiscountedReward

/-- The only action leads from `false` to the terminal state `true`. -/
abbrev arena : KernelArena where
  State := Bool
  Action b := if b then Empty else Unit
  next _ _ := FiniteLaw.pure true

instance (b : arena.State) : Decidable (IsEmpty (arena.Action b)) :=
  match b with
  | false => isFalse fun h => h.false ()
  | true => isTrue (inferInstanceAs (IsEmpty Empty))

/-- The action available at a nonterminal state. -/
def move (b : Bool) (live : ¬ IsEmpty (arena.Action b)) : arena.Action b :=
  match b with
  | false => ()
  | true => False.elim (live (inferInstanceAs (IsEmpty Empty)))

/-- The unique policy. -/
def policy : arena.StateHistoryPolicy :=
  fun _ history live => FiniteLaw.pure (move history.latest live)

/-- Reward one at the terminal state in every period, discount one half. -/
def utility : KernelArena.StateDiscountedPathUtility arena where
  reward _ state := if state then 1 else 0
  discount := 1 / 2
  discount_lt_one := by
    rw [← NNRat.coe_lt_coe]
    norm_num
  bound := 1
  reward_abs_le _ state := by cases state <;> simp

/-- The path law started at `false`. -/
def law : arena.StateEffectivePathLaw false :=
  policy.effectivePathLaw false

-- Periods one and two pay `1/2 + 1/4`: the terminal reward is repeated.
example : utility.center law 3 = 3 / 4 := by decide +kernel

example : utility.tailRadius 3 = 1 / 4 := by decide +kernel

-- The radius bounds the change at every later horizon.
example (extra : ℕ) :
    |utility.center law (3 + extra) - 3 / 4| ≤ 1 / 4 := by
  have hcenter : utility.center law 3 = 3 / 4 := by decide +kernel
  have hradius : (utility.tailRadius 3 : ℚ) = 1 / 4 := by decide +kernel
  simpa only [hcenter, hradius] using
    utility.abs_center_add_sub_center_le law 3 extra

end Examples.DiscountedReward
