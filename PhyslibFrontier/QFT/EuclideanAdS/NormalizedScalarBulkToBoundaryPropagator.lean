/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagatorBoundaryIntegral
/-!

# The normalised scalar bulk-to-boundary propagator

## i. Overview

In Euclidean anti-de Sitter space of dimension `d + 1`, a scalar field of scaling dimension `Δ`
behaves near the boundary as `z ^ (d − Δ)` times its boundary value. Here `z` is the radial
coordinate. The bulk-to-boundary propagator that builds the field from its boundary value is
`(z / (z² + ‖x − y‖²))^Δ` times the constant `Γ(Δ) / (π ^ (d/2) Γ(Δ − d/2))`. This file defines
the propagator with that constant.

The constant is fixed by the integral of the propagator over the boundary position `x` of the bulk
point. With the constant, that integral is exactly `z ^ (d − Δ)` when `Δ > d/2`. This is the
total weight of the delta function on the boundary to which `z ^ (Δ − d)` times the propagator
tends as `z` goes to zero. The normalised propagator still solves the Klein–Gordon equation.

## ii. Key results

- `EuclideanAdS.normalizedScalarBulkToBoundaryPropagator` : the normalised propagator.
- `EuclideanAdS.integral_normalizedScalarBulkToBoundaryPropagator` : its integral over the
  boundary.
- `EuclideanAdS.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_sub_mul_eq_zero` : its
  Klein–Gordon equation.

## iii. Table of contents

- A. The normalised propagator
- B. The integral over the boundary
- C. The Klein–Gordon equation

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (11), the propagator with its
  normalisation constant, and (12), its behaviour near the boundary.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace EuclideanAdS

variable {d : ℕ}

/-!

## A. The normalised propagator

-/

/-- The normalised bulk-to-boundary propagator of scaling dimension `Δ`, from the boundary point
`y` to a bulk point, in any boundary dimension `d`. It is the unnormalised propagator times
`Γ(Δ) / (π ^ (d/2) Γ(Δ − d/2))`. For `Δ > d/2` this constant makes the integral of the propagator
over the boundary position of the bulk point equal to the radial coordinate to the power `d − Δ`.
The first component of the bulk point is its radial coordinate and the second is its boundary
position. -/
def normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) (p : ℝ × Space d) : ℝ :=
  Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y p

variable {Δ z : ℝ} {x y : Space d}

lemma normalizedScalarBulkToBoundaryPropagator_eq (Δ : ℝ) (y : Space d) (p : ℝ × Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ y p =
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y p :=
  rfl

/-- The normalised bulk-to-boundary propagator is positive in the bulk, when the scaling dimension
exceeds half the dimension of the boundary. -/
lemma normalizedScalarBulkToBoundaryPropagator_pos (hΔ : d / 2 < Δ) (hz : 0 < z) :
    0 < normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq]
  exact mul_pos (div_pos (Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hΔ))
    (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ))))
    (scalarBulkToBoundaryPropagator_pos hz)

@[fun_prop]
lemma measurable_normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) :
    Measurable (normalizedScalarBulkToBoundaryPropagator Δ y) :=
  (measurable_scalarBulkToBoundaryPropagator Δ y).const_mul _

/-!

## B. The integral over the boundary

-/

/-- The integral of the normalised bulk-to-boundary propagator over the boundary position of the
bulk point is the radial coordinate to the power of the boundary dimension minus the scaling
dimension, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma integral_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d)
    (hz : 0 < z) :
    ∫ x, normalizedScalarBulkToBoundaryPropagator Δ y (z, x) = z ^ (d - Δ) := by
  have hΓ := (Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hΔ)).ne'
  have hc : π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2) ≠ 0 :=
    (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ))).ne'
  simp only [normalizedScalarBulkToBoundaryPropagator_eq]
  rw [integral_const_mul, integral_scalarBulkToBoundaryPropagator hΔ y hz, ← mul_assoc,
    div_mul_div_comm, mul_comm (Gamma Δ), div_self (mul_ne_zero hc hΓ), one_mul]

/-- The normalised bulk-to-boundary propagator at fixed positive radial coordinate is integrable
over the boundary position of the bulk point, when the scaling dimension exceeds half the
dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d)
    (hz : 0 < z) : Integrable fun x => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
  (integrable_scalarBulkToBoundaryPropagator hΔ y hz).const_mul _

/-!

## C. The Klein–Gordon equation

-/

variable (A : EuclideanAdS d)

/-- The normalised bulk-to-boundary propagator solves the Klein–Gordon equation in anti-de Sitter
space when the squared mass times the squared anti-de Sitter radius equals `Δ (Δ − d)`, where `Δ`
is the scaling dimension and `d` is the dimension of the boundary. -/
lemma laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_sub_mul_eq_zero {massSq : ℝ}
    {p : ℝ × Space d} (hm : massSq * A.radius ^ 2 = Δ * (Δ - d)) (hz : 0 < p.1) :
    A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) p -
      massSq * normalizedScalarBulkToBoundaryPropagator Δ y p = 0 := by
  have h : normalizedScalarBulkToBoundaryPropagator Δ y = fun q =>
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y q :=
    funext (normalizedScalarBulkToBoundaryPropagator_eq Δ y)
  rw [h, A.laplaceBeltrami_const_mul, mul_left_comm, ← mul_sub,
    A.laplaceBeltrami_scalarBulkToBoundaryPropagator_sub_mul_eq_zero hm hz, mul_zero]

end EuclideanAdS
