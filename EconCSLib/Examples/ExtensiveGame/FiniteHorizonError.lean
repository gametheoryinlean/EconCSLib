/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Examples.ExtensiveGame.RandomTermination
public import EconCSLib.GameTheory.ExtensiveGame.Execution.TruncationBound

/-!
# A sharp truncation radius

Pay two for an immediate win and minus two after a delay. The fair coin
gives a stopped expectation of one after one step and zero after two.
The computed radius at the first step is exactly the subsequent error.
-/

@[expose] public section

namespace Examples.RandomTermination

/-- The immediate win and the delayed outcome pay opposite amounts. -/
def signedPayoff (history : History) : ℚ :=
  if history.1 = State.win then 2 else -2

/-- Search checks horizons zero and one and accepts the second candidate. -/
theorem signedPayoff_search :
    balancedPolicy.searchTruncation initial signedPayoff 2 1 2 = some (1, 1, 1) := by
  decide +kernel

example : balancedPolicy.stoppedExpectedPayoffFrom initial 2 signedPayoff = 0 := by
  decide +kernel

example {later : ℕ} (hle : 1 ≤ later) :
    |balancedPolicy.stoppedExpectedPayoffFrom initial later signedPayoff - 1| ≤ 1 := by
  have hbound : ∀ history, arena.IsTerminal history.1 → |signedPayoff history| ≤ (2 : ℚ≥0) := by
    intro history _
    unfold signedPayoff
    split <;> norm_num
  simpa using (balancedPolicy.searchTruncation_error initial signedPayoff 2 hbound
    signedPayoff_search hle).1

end Examples.RandomTermination
