/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-!

# The Schwinger kernel of the scalar bulk-to-boundary propagator

## i. Overview

The scalar bulk-to-boundary propagator of scaling dimension `Δ` in Euclidean anti-de Sitter space
is `z ^ Δ` divided by the power `Δ` of `z² + ‖x − y‖²`. Here `z` is the radial coordinate of the
bulk point, `x` is its boundary position and `y` is the boundary point. A Schwinger parameter
`s` turns that denominator into an exponential. The propagator times `Γ(Δ)` is the integral over
`s > 0` of the Schwinger kernel `z ^ Δ s ^ (Δ − 1) exp (−s (z² + ‖x − y‖²))`.

The kernel is Gaussian in the boundary position of the bulk point. This is what makes the
integrals over the bulk point in Witten diagrams computable.

A Witten diagram with two propagators has one Schwinger parameter for each. The integral over
both parameters of the two kernels gives back the two propagators, each with its Gamma function.

The integral of the kernel over the boundary position `x` is a Gaussian integral. It is the first
step in integrating the propagator itself over the boundary.

## ii. Key results

- `EuclideanAdS.scalarBulkToBoundarySchwingerKernel` : the Schwinger kernel of the propagator.
- `EuclideanAdS.integral_scalarBulkToBoundarySchwingerKernel` : its integral over the Schwinger
  parameter is the propagator times a Gamma function.
- `EuclideanAdS.integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi` : the integral of two
  kernels over their two Schwinger parameters.
- `EuclideanAdS.integral_scalarBulkToBoundarySchwingerKernel_mk` : the integral of the kernel
  over the boundary position of the bulk point.

## iii. Table of contents

- A. The Schwinger kernel
- B. The integral over the Schwinger parameter
- C. The integral over two Schwinger parameters
- D. The integral over the boundary

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (11), the propagator.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]
* Wikipedia contributors, Schwinger parametrization, section "Description", the integral over
  the Schwinger parameter of an inverse power.
  <https://en.wikipedia.org/wiki/Schwinger_parametrization#Description>.
  [ref: wikipedia_schwinger_parametrization]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace EuclideanAdS

variable {d : ℕ}

/-!

## A. The Schwinger kernel

-/

/-- The Schwinger kernel of the unnormalised bulk-to-boundary propagator of scaling dimension `Δ`
from the boundary point `y`. It is the function of the Schwinger parameter `s` whose integral over
`s > 0` is `Γ(Δ)` times the propagator, for `Δ > 0` and a bulk point of positive radial
coordinate. The first component of the bulk point is its radial coordinate and the second is its
boundary position. -/
def scalarBulkToBoundarySchwingerKernel (Δ : ℝ) (y : Space d) (s : ℝ) (p : ℝ × Space d) : ℝ :=
  p.1 ^ Δ * s ^ (Δ - 1) * exp (-(s * (p.1 ^ 2 + ‖p.2 - y‖ ^ 2)))

variable {Δ Δ₀ Δ₁ s : ℝ} {p : ℝ × Space d}

lemma scalarBulkToBoundarySchwingerKernel_eq (Δ : ℝ) (y : Space d) (s : ℝ) (p : ℝ × Space d) :
    scalarBulkToBoundarySchwingerKernel Δ y s p =
      p.1 ^ Δ * s ^ (Δ - 1) * exp (-(s * (p.1 ^ 2 + ‖p.2 - y‖ ^ 2))) := rfl

lemma scalarBulkToBoundarySchwingerKernel_nonneg (Δ : ℝ) (y : Space d) (hs : 0 ≤ s)
    (hz : 0 ≤ p.1) : 0 ≤ scalarBulkToBoundarySchwingerKernel Δ y s p := by
  rw [scalarBulkToBoundarySchwingerKernel_eq]
  positivity

@[fun_prop]
lemma measurable_scalarBulkToBoundarySchwingerKernel (Δ : ℝ) (y : Space d) :
    Measurable fun q : ℝ × ℝ × Space d => scalarBulkToBoundarySchwingerKernel Δ y q.1 q.2 := by
  simp only [scalarBulkToBoundarySchwingerKernel_eq]
  fun_prop

/-!

## B. The integral over the Schwinger parameter

-/

/-- For a positive scaling dimension, the integral of the Schwinger kernel of the bulk-to-boundary
propagator over the positive values of the Schwinger parameter is the propagator times the Gamma
function of the scaling dimension. -/
lemma integral_scalarBulkToBoundarySchwingerKernel (hΔ : 0 < Δ) (y : Space d) (hz : 0 < p.1) :
    ∫ s in Ioi 0, scalarBulkToBoundarySchwingerKernel Δ y s p =
      Gamma Δ * scalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  have hq : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  simp only [scalarBulkToBoundarySchwingerKernel_eq, mul_assoc]
  rw [integral_const_mul]
  simp only [mul_comm _ (z ^ 2 + ‖x - y‖ ^ 2)]
  rw [integral_rpow_mul_exp_neg_mul_Ioi hΔ hq, scalarBulkToBoundaryPropagator_eq,
    div_eq_mul_one_div z, mul_rpow hz.le (by positivity)]
  ring

/-!

## C. The integral over two Schwinger parameters

-/

/-- At a bulk point, the integral over two Schwinger parameters of the Schwinger kernels of two
bulk-to-boundary propagators, times a power of the radial coordinate, is the two propagators times
that power and the Gamma functions of the two scaling dimensions. -/
lemma integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi (h₀ : 0 < Δ₀) (h₁ : 0 < Δ₁)
    (Δ₂ : ℝ) (y₀ y₁ : Space d) (hz : 0 < p.1) :
    ∫ q in Ioi 0 ×ˢ Ioi 0, scalarBulkToBoundarySchwingerKernel Δ₀ y₀ q.1 p *
      scalarBulkToBoundarySchwingerKernel Δ₁ y₁ q.2 p * p.1 ^ Δ₂ =
      Gamma Δ₀ * Gamma Δ₁ * (scalarBulkToBoundaryPropagator Δ₀ y₀ p *
        scalarBulkToBoundaryPropagator Δ₁ y₁ p * p.1 ^ Δ₂) := by
  rw [integral_mul_const, Measure.volume_eq_prod, setIntegral_prod_mul
    (fun s => scalarBulkToBoundarySchwingerKernel Δ₀ y₀ s p)
    (fun t => scalarBulkToBoundarySchwingerKernel Δ₁ y₁ t p),
    integral_scalarBulkToBoundarySchwingerKernel h₀ y₀ hz,
    integral_scalarBulkToBoundarySchwingerKernel h₁ y₁ hz]
  ring

/-- At a bulk point, the integral over two Schwinger parameters of the Schwinger kernels of two
bulk-to-boundary propagators, times a power of the radial coordinate, is positive. -/
lemma integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi_pos (h₀ : 0 < Δ₀) (h₁ : 0 < Δ₁)
    (Δ₂ : ℝ) (y₀ y₁ : Space d) (hz : 0 < p.1) :
    0 < ∫ q in Ioi 0 ×ˢ Ioi 0, scalarBulkToBoundarySchwingerKernel Δ₀ y₀ q.1 p *
      scalarBulkToBoundarySchwingerKernel Δ₁ y₁ q.2 p * p.1 ^ Δ₂ := by
  rw [integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi h₀ h₁ Δ₂ y₀ y₁ hz]
  exact mul_pos (mul_pos (Gamma_pos_of_pos h₀) (Gamma_pos_of_pos h₁))
    (mul_pos (mul_pos (scalarBulkToBoundaryPropagator_pos (x := p.2) hz)
      (scalarBulkToBoundaryPropagator_pos (x := p.2) hz)) (rpow_pos_of_pos hz _))

/-!

## D. The integral over the boundary

-/

/-- The integral of the Schwinger kernel of the bulk-to-boundary propagator over the boundary
position of the bulk point is, as a function of the positive Schwinger parameter, a power times a
decaying exponential. -/
lemma integral_scalarBulkToBoundarySchwingerKernel_mk (Δ : ℝ) (y : Space d) (hs : 0 < s)
    (z : ℝ) :
    ∫ x, scalarBulkToBoundarySchwingerKernel Δ y s (z, x) =
      π ^ (d / 2 : ℝ) * z ^ Δ * (s ^ (Δ - d / 2 - 1) * exp (-(z ^ 2 * s))) := by
  have h (x : Space d) : scalarBulkToBoundarySchwingerKernel Δ y s (z, x) =
      z ^ Δ * s ^ (Δ - 1) * exp (-(z ^ 2 * s)) * exp (-s * ‖x - y‖ ^ 2) := by
    rw [scalarBulkToBoundarySchwingerKernel_eq, mul_assoc _ (exp _), ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : Space d => exp (-s * ‖x‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm hs, Space.finrank_eq_dim,
    div_rpow pi_pos.le hs.le, show Δ - d / 2 - 1 = Δ - 1 - d / 2 by ring, rpow_sub hs (Δ - 1)]
  ring

end EuclideanAdS
