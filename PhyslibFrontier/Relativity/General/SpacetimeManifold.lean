/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Tactic.Variable
/-!

# Spacetime manifolds

## i. Overview

In general relativity the events of spacetime are the points of a smooth manifold `M`. The tangent
vectors at an event are the possible velocities of the particles and light rays which pass through
it. The gravitational field is extra data on this manifold, a Lorentzian metric, see
`LorentzianMetric`.

`SpacetimeManifold I M` is a `variable_alias` for the instances which make `M` a smooth manifold
with model `I`. It carries no data and is not a class. One only types

```
variable? {M : Type*} [SpacetimeManifold I M]
```

and Lean inserts the instances `TopologicalSpace M`, `ChartedSpace H M` and `IsManifold I ∞ M`
itself.

Steinbauer also assumes that a spacetime manifold is Hausdorff, second countable and connected.
These assumptions are not part of the alias. A result which needs one of them assumes it as an
instance of its own.

## ii. Key results

- `SpacetimeManifold` : the instances making a type a smooth manifold, the manifold of the events
  of a spacetime.

## iii. Table of contents

- A. The variable alias `SpacetimeManifold`

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (the manifold of a spacetime),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]

-/

@[expose] public section

open scoped ContDiff

namespace GeneralRelativity

/-!

## A. The variable alias `SpacetimeManifold`

-/

/-- The instances which make `M` a smooth manifold with model `I`, the manifold of the events of a
  spacetime. This is a `variable_alias`, to be used with `variable?`. -/
@[variable_alias]
structure SpacetimeManifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]

end GeneralRelativity
