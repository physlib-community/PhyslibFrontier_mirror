/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.Christoffel
/-!

# The Ricci tensor of a coordinate metric

## i. Overview

The Ricci tensor `R_ab = ∂_c Γ^c_ab - ∂_b Γ^c_ac + Γ^c_cd Γ^d_ab - Γ^c_bd Γ^d_ac` measures how the
volume of a small ball in spacetime differs from that in flat space. It is built from the
Christoffel symbols of the metric and their coordinate derivatives.

## ii. Key results

- `GeneralRelativity.ricciTensor` : the Ricci tensor of a coordinate metric.

## iii. Table of contents

- A. The Ricci tensor

## iv. References

* Wikipedia, Ricci curvature, section Definition via local coordinates on a smooth manifold.
  <https://en.wikipedia.org/wiki/Ricci_curvature#Definition_via_local_coordinates_on_a_smooth_manifold>.
  [ref: wikipedia_ricci_curvature]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The Ricci tensor

-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Ricci tensor `R_ab = ∂_c Γ^c_ab - ∂_b Γ^c_ac + Γ^c_cd Γ^d_ab - Γ^c_bd Γ^d_ac` of a
coordinate metric, at the point `p` of the chart. -/
noncomputable def ricciTensor (g : CoordinateMetric ι) (p : ι → ℝ) (a b : ι) : ℝ :=
  ∑ c, partialDerivative c (fun q => christoffel g q c a b) p -
    ∑ c, partialDerivative b (fun q => christoffel g q c a c) p +
    ∑ c, ∑ d, christoffel g p c c d * christoffel g p d a b -
    ∑ c, ∑ d, christoffel g p c b d * christoffel g p d a c

end GeneralRelativity
