/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.SecondPartial

/-!
# Wave operator from coordinate lines

## i. Overview

For scalar fields with pure second partial derivatives one can evaluate the wave
operator using only restrictions to coordinate lines. This is useful when a
series can be differentiated along each axis separately. We use the mostly
positive signature, opposite to the convention for `SpaceTime.dAlembertian`.

## ii. Key results

- `SpaceTime.waveOperator_eq_neg_dAlembertian` : comparison on twice continuously
  differentiable fields.

## iii. Table of contents

- A. Wave operator from coordinate lines

## iv. References

* Wikipedia contributors, D'Alembert operator, introduction, metric conventions.
  <https://en.wikipedia.org/wiki/D%27Alembert_operator>. [ref: wikipedia_dalembert_operator]

-/

@[expose] public section

noncomputable section

namespace SpaceTime

/-!
## A. Wave operator from coordinate lines
-/

/-- The four-dimensional wave operator, spatial Laplacian minus second time derivative. -/
def waveOperator (φ : SpaceTime 3 → ℂ) (x : SpaceTime 3) : ℂ :=
  (∑ i : Fin 3, secondPartial φ x (.inr i)) - secondPartial φ x (.inl 0)

/-- On twice continuously differentiable fields the mostly positive wave operator
is the negative of the mostly negative d'Alembertian. -/
lemma waveOperator_eq_neg_dAlembertian {φ : SpaceTime 3 → ℂ} (h : ContDiff ℝ 2 φ) :
    waveOperator φ = -dAlembertian φ := by
  funext x
  simp [waveOperator, secondPartial_eq h, dAlembertian_apply, Fintype.sum_sum_type,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, sub_eq_add_neg, add_comm]

end SpaceTime
