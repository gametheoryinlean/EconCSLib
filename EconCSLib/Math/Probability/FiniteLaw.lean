/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw.Product
public import EconCSLib.Math.Probability.FiniteLaw.Coupling
public import EconCSLib.Math.Probability.FiniteLaw.Conditioning
public import EconCSLib.Math.Probability.FiniteLaw.DeferredSampling
public import EconCSLib.Math.Probability.FiniteLaw.Bounds
public import EconCSLib.Math.Probability.FiniteLaw.Prune

/-!
# Executable finite probability

Aggregate import for executable finite probability laws with exact
nonnegative-rational weights. Read `Core` for the sparse representation and
semantic equivalence, then `Product`, `Conditioning`, `Coupling`, and
`DeferredSampling` for composition and conditioning results.

`Measure` is a separate opt-in analytic bridge; importing this executable
aggregate does not import the measure-theoretic layer.
-/
