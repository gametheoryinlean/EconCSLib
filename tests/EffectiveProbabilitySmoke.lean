/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

import EconCSLib.Math.Probability.Effective
meta import EconCSLib.Math.Probability.Effective
import Lean.Elab.Command

/-!
# Measure-free probability queries

Check both endpoints of exact rational enclosures, including after binding a
source law to a constant kernel. Only the executable aggregate is in scope.
-/

open EffectiveProbability EffectiveProbability.UniformUnitInterval

run_cmd do
  let env ← Lean.getEnv
  for entry in env.header.modules do
    if (`Mathlib.MeasureTheory).isPrefixOf entry.module ||
        (`Mathlib.Probability).isPrefixOf entry.module ||
        (`EconCSLib.GameTheory).isPrefixOf entry.module ||
        (`EconCSLib.Examples).isPrefixOf entry.module then
      throwError "Unexpected effective probability dependency {entry.module}"

private def middle : EventCode := [(1/4, 3/4)]

private def observable : SimpleObservable EventCode :=
  .add (.const 1) (.scale 2 (.indicator middle))

private def endpoints (oracle : RatOracle) : ℚ × ℚ :=
  let result := oracle.query (1/100) (by norm_num)
  (result.lower, result.upper)

#guard endpoints (law.mass middle) = (1/2, 1/2)
#guard expectRat observable = 2
#guard endpoints (law.expect observable) = (2, 2)

private def source : EffectiveLaw Unit where
  mass _ := RatOracle.exact 1

#guard endpoints ((source.bind (kernel Unit)).mass middle) = (1/2, 1/2)
#guard endpoints ((source.bind (kernel Unit)).expect observable) = (2, 2)
