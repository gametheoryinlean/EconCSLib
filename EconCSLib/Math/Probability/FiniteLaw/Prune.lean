/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw.Core

/-!
# Pruning zero-weight occurrences of finite laws

`FiniteLaw.dropZeroWeights` preserves the order and multiplicity of positive
occurrences without comparing outcomes. Applying it before `bind` avoids
evaluating continuations at zero-weight occurrences. Once zero weights are
removed from both results, even the lists of weighted atoms agree.
-/

@[expose] public section

namespace FiniteLaw

variable {α β : Type*}

/-- Discard just the zero-weight occurrences, without renormalizing. -/
def dropZeroWeights (law : FiniteLaw α) : FiniteLaw α where
  atoms := law.atoms.filter fun atom => atom.2 != 0
  normalized := by
    simpa only [List.filter_map, Function.comp_def] using
      (law.atoms.map Prod.snd).sum_filter_bne_zero.trans law.normalized

@[simp]
theorem mem_dropZeroWeights (law : FiniteLaw α) (atom : α × ℚ≥0) :
    atom ∈ law.dropZeroWeights.atoms ↔ atom ∈ law.atoms ∧ atom.2 ≠ 0 := by
  simp [dropZeroWeights]

/-- Pruning preserves every rational expectation. -/
theorem dropZeroWeights_equivalent (law : FiniteLaw α) :
    law.dropZeroWeights.Equivalent law := by
  intro value
  simp only [dropZeroWeights]
  induction law.atoms with
  | nil => rfl
  | cons atom atoms ih =>
      by_cases h : atom.2 = 0 <;> simp [h, ih]

/-- Pruning the input before binding preserves the exact list of positive
output occurrences, including any repeated outcomes. -/
@[simp]
theorem dropZeroWeights_bind_dropZeroWeights (law : FiniteLaw α) (next : α → FiniteLaw β) :
    (law.dropZeroWeights.bind next).dropZeroWeights = (law.bind next).dropZeroWeights := by
  ext1
  simp only [dropZeroWeights, bind_atoms]
  induction law.atoms with
  | nil => rfl
  | cons atom atoms ih =>
      by_cases h : atom.2 = 0
      · simp [h, List.filter_map, Function.comp_def, ih]
      · simp [h, ih]

end FiniteLaw
