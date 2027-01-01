/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Kink
/-!

# The time-dependent φ⁴ field equation

## i. Overview

The φ⁴ field equation in one space dimension is `∂²φ/∂t² - ∂²φ/∂x² + V'(φ) = 0`, where `V` is the
double-well potential and the speed of light is one. Its left-hand side measures how far a field is
from being a solution. It vanishes for the static kink.

The derivatives are Lean's `deriv`, which is zero where a function is not differentiable. So the
left-hand side has this meaning for twice differentiable fields.

## ii. Key results

- `ScalarField.PhiFour.fieldEquationResidual` : the left-hand side of the field equation.
- `ScalarField.PhiFour.fieldEquationResidual_kink` : the static kink is a solution.

## iii. Table of contents

- A. The field equation

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [Eq. (2.2)](https://arxiv.org/pdf/2009.00355#page=3), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

variable (P : PhiFour)

/-!

## A. The field equation

-/

/-- The left-hand side `∂²φ/∂t² - ∂²φ/∂x² + V'(φ)` of the φ⁴ field equation at time `t` and position
`x`, where `V` is the potential. A twice differentiable field solves the field
equation when this vanishes everywhere. -/
def fieldEquationResidual (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (deriv fun s => φ s x) t - deriv (deriv (φ t)) x + deriv P.potential (φ t x)

/-- The static φ⁴ kink solves the time-dependent φ⁴ field equation. -/
lemma fieldEquationResidual_kink (x₀ t x : ℝ) :
    P.fieldEquationResidual (fun _ => P.kink x₀) t x = 0 := by
  simp [fieldEquationResidual, P.deriv_deriv_kink]

end ScalarField.PhiFour
