/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.RicciTensor
/-!

# The scalar curvature of a coordinate metric

## i. Overview

The scalar curvature `R` is the simplest measure of how curved spacetime is. It is a single number
at each point, and it does not depend on the choice of coordinates. It is the Lagrangian of general
relativity, whose action is the integral of the scalar curvature over spacetime.

The scalar curvature `R = g^ab R_ab` is the trace of the Ricci tensor `R_ab`, taken with the
inverse metric `g^ab`.

In an Einstein space the Ricci tensor is a constant `k` times the metric. The scalar curvature is
then `k` times the number of dimensions of spacetime.

## ii. Key results

- `GeneralRelativity.scalarCurvature` : the scalar curvature of a coordinate metric.
- `GeneralRelativity.scalarCurvature_of_ricciTensor_eq` : the scalar curvature when the Ricci
  tensor is proportional to the metric.

## iii. Table of contents

- A. The scalar curvature

## iv. References

* Wikipedia, Scalar curvature, section Definition.
  <https://en.wikipedia.org/wiki/Scalar_curvature#Definition>.
  [ref: wikipedia_scalar_curvature]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The scalar curvature

-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar curvature `R = g^ab R_ab` of a coordinate metric with inverse components `g^ab` and
Ricci tensor `R_ab`, at the point `p` of the chart. -/
noncomputable def scalarCurvature (g : CoordinateMetric ι) (p : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, g.inverse p a b * ricciTensor g p a b

/-- When the Ricci tensor at a point is a constant `k` times the metric, the scalar curvature there
is `k` times the number of dimensions of spacetime. -/
lemma scalarCurvature_of_ricciTensor_eq {g : CoordinateMetric ι} {p : ι → ℝ} (hp : p ∈ g.domain)
    {k : ℝ} (h : ∀ a b, ricciTensor g p a b = k * g.components p a b) :
    scalarCurvature g p = k * Fintype.card ι := by
  have hrow (a : ι) : ∑ b, g.inverse p a b * ricciTensor g p a b = k := by
    calc ∑ b, g.inverse p a b * ricciTensor g p a b
        = k * ∑ b, g.inverse p a b * g.components p b a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [h, g.components_comm hp a b]
          ring
      _ = k := by simp [g.sum_inverse_mul_components hp]
  simp only [scalarCurvature, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end GeneralRelativity
