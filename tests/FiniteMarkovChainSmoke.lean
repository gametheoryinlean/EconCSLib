/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.Examples.FiniteMarkovChain

/-!
# Executable finite absorbing-chain regressions

Evaluate the main-library algorithms on the worked models. Guards check exact
rational outputs and failure branches; proof declarations use the ordinary
kernel-checked examples and the separate declaration audit.
-/

open FiniteMarkovChain Examples.FiniteMarkovChain

section Geometric

#guard geometric.autoCheck
#guard geometric.autoBound = 1 / 4
#guard geometric.autoSolve.map (fun vt => (vt.1 (.inl 0), vt.2 (.inl 0))) = .ok (6, 2)
#guard (geometric.run 0 0).mass (.inl 0) = 1
#guard (geometric.run 2 0).mass (.inl 0) = 1 / 4
#guard (geometric.run 2 0).mass (.inr (0, 0)) = 1 / 2
#guard (geometric.run 2 0).mass (.inr (1, 0)) = 1 / 4
#guard (geometric.run 2 0).mass (.inr (2, 0)) = 0
#guard (geometric.solve 0 (1 / 2) matches .error .absorptionBound)
#guard (geometric.solve 1 1 matches .error .absorptionBound)
#guard (geometric.solve 1 (-1) matches .error .absorptionBound)
#guard (Chain.solveLinear (0 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1)).isNone

-- A completed hit is retained. A fresh hit counts the elapsed step.
#guard ((geometric.run 1 0).bind (geometric.resume 1 2)).mass (.inr (0, 0)) = 1 / 2
#guard ((geometric.run 1 0).bind (geometric.resume 1 2)).mass (.inr (2, 0)) = 1 / 8
#guard ((geometric.run 1 0).bind (geometric.resume 1 2)).mass (.inl 0) = 1 / 8
#guard ((geometric.run 1 0).bind (geometric.resume 1 2)).atoms = (geometric.run 3 0).atoms

end Geometric

section NamedResults

-- A one-step certificate fails at state zero. Two steps suffice.
#guard (twoStage.solve 1 (1/2) matches .error .absorptionBound)
#guard (twoStage.solve 2 (1/2)).map (fun s =>
  (Chain.expectedReward s (.inl 0), Chain.expectedDuration s (.inl 0))) = .ok (2, 3)
#guard twoStage.autoSolve.map (fun s =>
  (Chain.expectedReward s (.inl 0), Chain.expectedDuration s (.inl 0))) = .ok (2, 3)
#guard twoStage.autoSolve.map (fun s =>
  (Chain.expectedReward s (.inr 0), Chain.expectedDuration s (.inr 0))) = .ok (-2, 0)
#guard (partiallyClosed.autoSolve.map (fun s => Chain.expectedReward s (.inl 0))
  matches .error .absorptionBound)

end NamedResults

section MultipleStates

#guard twoStage.autoCheck
#guard twoStage.autoSolve.map (fun vt => (vt.1 (.inl 0), vt.2 (.inl 0))) = .ok (2, 3)
#guard twoStage.autoSolve.map (fun vt => (vt.1 (.inl 1), vt.2 (.inl 1))) = .ok (2, 2)
#guard twoStage.autoSolve.map (fun vt => (vt.1 (.inr 0), vt.2 (.inr 0))) = .ok (-2, 0)
#guard (twoStage.run 1 0).mass (.inl 1) = 1
#guard (twoStage.run 2 0).mass (.inr (1, 0)) = 1 / 4
#guard (twoStage.run 2 0).mass (.inr (1, 1)) = 1 / 4
#guard branching.autoCheck
#guard branching.autoSolve.map (fun vt => (vt.1 (.inl 0), vt.2 (.inl 0))) = .ok (2, 3 / 2)
#guard branching.autoSolve.map (fun vt => (vt.1 (.inl 1), vt.2 (.inl 1))) = .ok (6, 1)
#guard (branching.run 2 0).mass (.inr (0, 0)) = 1 / 2
#guard (branching.run 2 0).mass (.inr (1, 1)) = 1 / 2
#guard cyclic.autoCheck
#guard cyclic.autoSolve.map (fun vt => (vt.1 (.inl 0), vt.2 (.inl 0))) = .ok (5, 4)
#guard cyclic.autoSolve.map (fun vt => (vt.1 (.inl 1), vt.2 (.inl 1))) = .ok (5, 3)
#guard (cyclic.run 3 0).mass (.inr (1, 0)) = 1 / 2
#guard (cyclic.run 3 0).mass (.inl 1) = 1 / 2

end MultipleStates

section DomainBoundaries

-- Rejection covers the supplied domain even though one particular start succeeds.
#guard !partiallyClosed.autoCheck
#guard (partiallyClosed.autoSolve matches .error .absorptionBound)
#guard (partiallyClosed.run 1 0).mass (.inr (0, 0)) = 1
#guard partiallyClosed.survival 8 1 = 1
#guard terminalOnly.autoCheck
#guard terminalOnly.autoBound = 0
#guard terminalOnly.autoSolve.map (fun vt => (vt.1 (.inr 0), vt.2 (.inr 0))) = .ok (-3, 0)

-- An empty terminal type leaves a nonempty nonterminal domain unfinished.
private def noTerminal : Chain 1 0 where
  nonterminal _ _ := 1
  terminal _ a := Fin.elim0 a
  normalized := by intro i; simp
  reward := Fin.elim0

#guard !noTerminal.autoCheck
#guard (noTerminal.autoSolve matches .error .absorptionBound)
#guard ((noTerminal.run 2 0).bind (noTerminal.resume 2 3)).mass (.inl 0) = 1
#guard ((partiallyClosed.run 1 1).bind (partiallyClosed.resume 1 2)).atoms =
  (partiallyClosed.run 3 1).atoms

end DomainBoundaries
