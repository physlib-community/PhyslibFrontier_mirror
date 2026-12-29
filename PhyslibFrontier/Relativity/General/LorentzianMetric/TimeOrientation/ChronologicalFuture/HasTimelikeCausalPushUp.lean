/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.Basic
/-!

# Push-up with the timelike leg first

## i. Overview

We assume that a causal journey with a timelike leg first can be replaced by a timelike
journey between the same events. This is a hypothesis on the spacetime.

## ii. Key results

- `LorentzianMetric.TimeOrientation.HasTimelikeCausalPushUp` : timelike-first push-up.

## iii. Table of contents

- A. Timelike-first push-up

## iv. References

* B. O'Neill, Semi-Riemannian Geometry, Chapter 10, Proposition 46.
  <https://doi.org/10.1016/S0079-8169(08)60045-8>. [ref: oneill1983semi]

-/
@[expose] public section


open scoped Manifold ContDiff Topology

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation)

/-!

## A. Timelike-first push-up

-/

/-- A timelike journey followed by a causal one has timelike-related endpoints. -/
def HasTimelikeCausalPushUp : Prop :=
  ∀ ⦃x y z⦄, y ∈ T.chronologicalFuture x → z ∈ T.causalFuture y → z ∈ T.chronologicalFuture x

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
