/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.ScalarCurvature
/-!

# The Einstein tensor of a coordinate metric

## i. Overview

The Einstein tensor `G_ab = R_ab - ½ R g_ab` is the combination of the Ricci tensor `R_ab`, the
scalar curvature `R` and the metric `g_ab` that appears in the Einstein equation. There it is set
equal to the energy and momentum of matter.

In an Einstein space the Ricci tensor is a constant `k` times the metric. The Einstein tensor is
then `(1 - n/2) k` times the metric, where `n` is the number of dimensions of spacetime.

## ii. Key results

- `GeneralRelativity.einsteinTensor` : the Einstein tensor of a coordinate metric.
- `GeneralRelativity.einsteinTensor_of_ricciTensor_eq` : the Einstein tensor when the Ricci tensor
  is proportional to the metric.

## iii. Table of contents

- A. The Einstein tensor

## iv. References

* Wikipedia, Einstein tensor, section Definition.
  <https://en.wikipedia.org/wiki/Einstein_tensor#Definition>.
  [ref: wikipedia_einstein_tensor]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The Einstein tensor

-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Einstein tensor `G_ab = R_ab - ½ R g_ab` of a coordinate metric with components `g_ab`,
Ricci tensor `R_ab` and scalar curvature `R`, at the point `p` of the chart. -/
noncomputable def einsteinTensor (g : CoordinateMetric ι) (p : ι → ℝ) (a b : ι) : ℝ :=
  ricciTensor g p a b - 1 / 2 * scalarCurvature g p * g.components p a b

/-- When the Ricci tensor at a point is a constant `k` times the metric, the Einstein tensor there
is `(1 - n/2) k` times the metric, where `n` is the number of dimensions of spacetime. -/
lemma einsteinTensor_of_ricciTensor_eq {g : CoordinateMetric ι} {p : ι → ℝ} (hp : p ∈ g.domain)
    {k : ℝ} (h : ∀ a b, ricciTensor g p a b = k * g.components p a b) (a b : ι) :
    einsteinTensor g p a b = (1 - Fintype.card ι / 2) * k * g.components p a b := by
  rw [einsteinTensor, scalarCurvature_of_ricciTensor_eq hp h, h]
  ring

end GeneralRelativity
