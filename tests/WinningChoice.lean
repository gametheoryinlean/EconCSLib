/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/

import EconCSLib.Examples.ExtensiveGame.WinningChoice

/-!
# Execute backward induction and strategy extraction

Test the compiled recursion independently of the proof of its equations.
The action order is false, true. Only true wins the first game, while
both actions win the second.
-/

open ExtensiveGame.ControlledObservedGame Examples.WinningChoice

run_cmd do
  unless backwardWinner structural inductionData root == 0 do
    throwError "Player zero should win by choosing true"
  let selected : Bool := PureStrategy.actionAt game (backwardStrategy structural inductionData)
    root root_mover ⟨true⟩
  unless selected do
    throwError "The strategy failed to skip the losing move"
  let first : Bool := PureStrategy.actionAt game (backwardStrategy tiedStructural tiedData)
    root tiedMover ⟨false⟩
  if first then
    throwError "The strategy failed to keep the first winning move"
