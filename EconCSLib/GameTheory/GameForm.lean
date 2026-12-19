/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.GameForm.Basic
public import EconCSLib.GameTheory.GameForm.Strategic
public import EconCSLib.GameTheory.GameForm.Continuation.Core
public import EconCSLib.GameTheory.GameForm.Continuation.Simulation
public import EconCSLib.GameTheory.GameForm.Continuation.Iso
public import EconCSLib.GameTheory.GameForm.IndexedContinuation
public import EconCSLib.GameTheory.GameForm.Law
public import EconCSLib.GameTheory.GameForm.Distribution

/-!
# EconCSLib.GameTheory.GameForm

Stable aggregate import for representation-neutral game-form semantics.
`GameForm.Strategic` supplies the interpretation in `StrategicGame`.

The layer is split into deterministic outcomes, normalized outcome laws,
families of continuation game forms sharing one complete strategy space, and
an arbitrary-index adapter for bounded, total, or limiting semantics.

Law realization supports both exact lists and equality in distribution.
The `GameForm.LimitNash` path is available by explicit import;
it is not part of this stable aggregate.
-/

@[expose] public section
