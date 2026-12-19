/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Execution.StoppedExecution

/-!
# Terminal-aware stopped execution

This regression verifies that a history policy is never queried for an action
after execution has reached a terminal state.
-/

@[expose] public section

namespace Examples.TerminalStoppedExecution

/-- The two states of the stopped-execution example. -/
inductive State
  | root
  | terminal

/-- An arena with a single move from the root to a terminal state. -/
def arena : Arena where
  State := State
  Action
    | .root => PUnit
    | .terminal => PEmpty
  next
    | .root, _ => .terminal

/-- Take the unique action whenever the history is nonterminal. -/
def policy : arena.HistoryPolicy State.root :=
  fun current hnonterminal => by
    cases h : current.1 with
    | root =>
        exact PUnit.unit
    | terminal =>
        have hterminal : arena.IsTerminal current.1 := by
          rw [h]
          exact ⟨fun action => nomatch action⟩
        exact (hnonterminal hterminal).elim

/-- Decide terminality by inspecting the endpoint. -/
local instance terminalDecidable :
    (s : arena.State) → Decidable (arena.IsTerminal s) :=
  fun s =>
    match s with
    | .root =>
        isFalse fun hterminal =>
          hterminal.false PUnit.unit
    | .terminal =>
        isTrue ⟨fun action => nomatch action⟩

theorem one_step_reaches_terminal :
    (arena.stoppedHistory policy 1).1 = State.terminal := by
  rfl

theorem extra_fuel_does_not_move :
    arena.stoppedHistory policy 5 = arena.stoppedHistory policy 1 := by
  have hterminal : arena.IsTerminal (arena.stoppedHistory policy 1).1 := by
    rw [one_step_reaches_terminal]
    change IsEmpty PEmpty
    exact ⟨fun action => nomatch action⟩
  exact arena.stoppedHistoryFrom_add_of_terminal
      policy (Arena.HistoryFrom.nil arena State.root) 1 4 hterminal

end Examples.TerminalStoppedExecution
