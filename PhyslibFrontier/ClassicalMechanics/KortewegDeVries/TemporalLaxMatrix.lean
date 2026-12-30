/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Mul
/-!

# Temporal KdV Lax matrix

## i. Overview

The temporal matrix generates time evolution of the auxiliary vector in the KdV
spectral problem. Its spatial derivative contains the dispersion term of the wave equation.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.temporalLaxMatrix` gives the time evolution generator.

## iii. Table of contents

- A. Temporal KdV Lax matrix

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5, equation (5.3)](https://arxiv.org/pdf/1606.02946#page=24) and
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Temporal KdV Lax matrix

-/

/-- The temporal KdV Lax matrix for a wave `u` at spectral parameter `a`. -/
def temporalLaxMatrix (u : ℝ → ℝ → ℝ) (a t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-deriv (u t) x, -4 * a - 2 * u t x;
    4 * a ^ 2 - 2 * a * u t x + deriv (deriv (u t)) x - 2 * u t x ^ 2, deriv (u t) x]

variable {u : ℝ → ℝ → ℝ} (a : ℝ)

lemma hasDerivAt_temporalLaxMatrix_one_zero {t x : ℝ}
    (h : DifferentiableAt ℝ (u t) x)
    (h₃ : DifferentiableAt ℝ (deriv (deriv (u t))) x) :
    HasDerivAt (fun y => temporalLaxMatrix u a t y 1 0)
      (deriv (deriv (deriv (u t))) x - (2 * a + 4 * u t x) * deriv (u t) x) x := by
  have d := h.hasDerivAt
  convert (((hasDerivAt_const x (4 * a ^ 2)).sub (d.const_mul (2 * a))).add
    h₃.hasDerivAt).sub ((d.pow 2).const_mul 2) using 1
  · rfl
  norm_num
  ring

end ClassicalMechanics.KortewegDeVries
