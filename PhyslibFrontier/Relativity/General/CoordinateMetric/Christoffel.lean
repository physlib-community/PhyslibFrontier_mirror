/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Calculus.PartialDerivative
public import PhyslibFrontier.Relativity.General.CoordinateMetric.Basic
/-!

# The Christoffel symbols of a coordinate metric

## i. Overview

The Christoffel symbols `Γ^c_ab = ½ g^cd (∂_a g_db + ∂_b g_da - ∂_d g_ab)` of a coordinate metric
describe how the coordinate basis turns from point to point. They determine the curvature.

The chart is `ι → ℝ` for a finite set `ι` of coordinate labels. The metric and its inverse are a
`GeneralRelativity.CoordinateMetric`.

## ii. Key results

- `GeneralRelativity.christoffel` : the Christoffel symbols of a coordinate metric.
- `GeneralRelativity.christoffel_of_diagonal` : the Christoffel symbols when the inverse metric is
  diagonal.

## iii. Table of contents

- A. The Christoffel symbols

## iv. References

* Wikipedia, Christoffel symbols, section Christoffel symbols of the second kind (symmetric
  definition).
  <https://en.wikipedia.org/wiki/Christoffel_symbols#Christoffel_symbols_of_the_second_kind_(symmetric_definition)>.
  [ref: wikipedia_christoffel_symbols]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The Christoffel symbols

-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Christoffel symbol `Γ^c_ab = ½ g^cd (∂_a g_db + ∂_b g_da - ∂_d g_ab)` of a coordinate
metric with components `g_ab` and inverse components `g^ab`, at the point `p` of the chart. -/
noncomputable def christoffel (g : CoordinateMetric ι) (p : ι → ℝ) (c a b : ι) : ℝ :=
  1 / 2 * ∑ d, g.inverse p c d *
    (partialDerivative a (fun q => g.components q d b) p +
      partialDerivative b (fun q => g.components q d a) p -
      partialDerivative d (fun q => g.components q a b) p)

/-- When the inverse metric is diagonal at a point, each Christoffel symbol there involves only one
component of the inverse metric. -/
lemma christoffel_of_diagonal {g : CoordinateMetric ι} {p : ι → ℝ}
    (h : ∀ c d, c ≠ d → g.inverse p c d = 0) (c a b : ι) :
    christoffel g p c a b = 1 / 2 * g.inverse p c c *
      (partialDerivative a (fun q => g.components q c b) p +
        partialDerivative b (fun q => g.components q c a) p -
        partialDerivative c (fun q => g.components q a b) p) := by
  rw [christoffel, Finset.sum_eq_single c]
  · ring
  · intro d _ hd
    rw [h c d hd.symm, zero_mul]
  · simp

end GeneralRelativity
