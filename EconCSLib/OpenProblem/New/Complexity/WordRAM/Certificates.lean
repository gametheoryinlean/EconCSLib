/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.OpenProblem.New.Complexity.WordRAM.Search

/-!
# Fixed executable certificate checkers

Acceptance is a literal output bit of the original interpreter. Each application
separately states soundness and completeness for its mathematical relation.
-/

@[expose] public section
section

namespace EconCSLib.OpenProblem.New.WordRAM.Certificates
open FiniteData

/-- One finite checker with a uniform polynomial acceptance-time bound. -/
structure Verifier where
  /-- Word RAM model used to verify certificates. -/
  model : Model
  /-- Program that checks the proposed witness. -/
  program : Program
  /-- Leading coefficient of the polynomial time bound. -/
  coefficient : ℕ
  /-- Degree of the polynomial time bound. -/
  exponent : ℕ

/-- Acceptance must occur in a bounded actual execution on the framed input/certificate
pair. Nonaccepting inputs may reject or fail to halt. -/
def Verifier.Accepts (verifier : Verifier) (input certificate : Code) : Prop :=
  ∃ fuel,
    let framed := pairCode input certificate
    let result := Search.execution verifier.model verifier.program fuel framed
    result.termination = .halted (words [true]) ∧
    result.cost ≤ verifier.coefficient *
      (bitSize verifier.model framed + 1) ^ verifier.exponent

end EconCSLib.OpenProblem.New.WordRAM.Certificates

end
