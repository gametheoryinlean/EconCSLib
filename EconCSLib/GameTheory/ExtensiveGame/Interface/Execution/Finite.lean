/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EconCSLib.GameTheory.ExtensiveGame.Execution.History
import EconCSLib.GameTheory.ExtensiveGame.Execution.Length
import EconCSLib.GameTheory.ExtensiveGame.Execution.StoppedExecution
import EconCSLib.GameTheory.ExtensiveGame.Execution.StochasticExecution
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelArena
import EconCSLib.GameTheory.ExtensiveGame.Execution.Discrete.KernelTrajectory

/-!
# Finite-horizon execution

Execute terminal-aware policies on typed arena histories or on discrete
kernel arenas. A `HistoryPolicy` chooses actions only at nonterminal
endpoints, so execution stops at terminal states instead of requiring a
total chooser. `FiniteLaw` supplies exact rational weights for stochastic
execution. `KernelArena.traceLawFrom` records the visited states, and
`Arena.stochasticHistoryLawFrom` records complete typed histories.
-/
