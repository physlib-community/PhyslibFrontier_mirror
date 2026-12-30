/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.CoordinateProfile

/-!
# Pure second derivatives along coordinate lines

## i. Overview

For scalar fields with pure second partial derivatives one can evaluate the wave
operator using only restrictions to coordinate lines. This is useful when a
series can be differentiated along each axis separately. We use the mostly
positive signature, opposite to the convention for `SpaceTime.dAlembertian`.

## ii. Key results

- `SpaceTime.secondPartial_eq` : comparison with repeated spacetime derivatives.

## iii. Table of contents

- A. Pure second derivatives

## iv. References

* Wikipedia contributors, D'Alembert operator, introduction, metric conventions.
  <https://en.wikipedia.org/wiki/D%27Alembert_operator>. [ref: wikipedia_dalembert_operator]

-/

@[expose] public section

noncomputable section

namespace SpaceTime

/-!
## A. Pure second derivatives
-/

/-- Pure second partial derivative in an inertial coordinate. -/
def secondPartial (φ : SpaceTime 3 → ℂ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  _root_.deriv (_root_.deriv (coordinateProfile φ x μ)) 0

lemma secondPartial_eq {φ : SpaceTime 3 → ℂ} (h : ContDiff ℝ 2 φ)
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    secondPartial φ x μ = deriv μ (deriv μ φ) x := by
  rw [secondPartial, deriv_coordinateProfile (h.differentiable (by norm_num)),
    deriv_coordinateProfile (differentiable_deriv μ φ h)]
  simp [coordinateProfile]

end SpaceTime
