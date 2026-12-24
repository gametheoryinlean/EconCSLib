/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.GameTheory.ExtensiveGame.Interface.Winning.Stochastic

/-!
# Stochastic logical-winning import boundary

The stochastic winning facade combines complete-play winning conditions with
the discrete measure-valued infinite history law. The non-atomic analytic
kernel arena remains a separate opt-in path.
-/

example := @Arena.WinningConditionFrom.AEWinningUnder
example := @Arena.WinningConditionFrom.IsAlmostSurelyWinningUnder
example := @Arena.StochasticHistoryPolicy.isAlmostSurelyWinning_of_forall
example := @Arena.pathLaw_ae_isCompletePlayPathFrom

namespace ArbitraryMeasureBoundary

open MeasureTheory

variable {A : Arena} {start : A.State}
  {current : A.HistoryFrom start} {N : Type*}
  [MeasurableSpace (A.HistoryFrom start)]

/-- The arbitrary-measure predicate is intentionally vacuous under the zero
measure. The probability-certified predicate instead bundles normalization
with the supplied measure. -/
example (W : A.WinningConditionFrom current N) (i : N) :
    W.AEWinningUnder
      (0 : Measure (ℕ → A.HistoryFrom start)) i := by
  simp [Arena.WinningConditionFrom.AEWinningUnder]

end ArbitraryMeasureBoundary

-- Test declaration visibility independently of diagnostic wording.
run_cmd do
  let env ← Lean.getEnv
  for name in [
      `MeasurableKernelArena] do
    if env.contains name then
      throwError "Unexpected import of {name}"
