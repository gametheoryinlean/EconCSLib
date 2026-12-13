/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw
import Mathlib.Tactic.NormNum

/-!
# Two fair tosses given at least one head

Use `true` for heads. A ticket pays three units for two heads and zero
otherwise. Before observing the tosses, the ticket is worth three quarters.
If we learn that at least one toss landed heads, three equally likely pairs
remain and the ticket is worth one. The observation does not say which toss
landed heads.
-/

@[expose] public section

namespace Examples.FiniteLaw

/-- One fair toss, represented by two rationally weighted outcomes. -/
def coin : FiniteLaw Bool where
  atoms := [(false, 1 / 2), (true, 1 / 2)]
  normalized := by norm_num

/-- Independence assigns one quarter to each ordered pair. -/
def tosses : FiniteLaw (Bool × Bool) := FiniteLaw.independentPair coin coin

/-- The ticket pays only on the pair of heads. -/
def ticket (pair : Bool × Bool) : ℚ := if pair.1 && pair.2 then 3 else 0

example : tosses.mass (true, true) = 1 / 4 := by decide +kernel
example : tosses.expectRat ticket = 3 / 4 := by decide +kernel

/-- An observer announces whether at least one toss landed heads. -/
def atLeastOneHead (pair : Bool × Bool) : Bool := pair.1 || pair.2

example : tosses.eventMass atLeastOneHead = 3 / 4 := by decide +kernel

/-- Map the payoff calculation over the optional posterior. -/
def priceGiven (event : Bool × Bool → Bool) : Option ℚ :=
  (tosses.condition? event).map (fun posterior => posterior.expectRat ticket)

example : priceGiven atLeastOneHead = some 1 := by decide +kernel

-- Observing two tails is possible. The ticket is then worthless.
example : priceGiven (fun pair => !atLeastOneHead pair) = some 0 := by decide +kernel

-- An impossible observation gives no posterior.
example : priceGiven (fun _ => false) = none := by decide +kernel

end Examples.FiniteLaw
