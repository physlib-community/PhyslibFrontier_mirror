/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.NormalizedScalarBulkToBoundaryPropagator
/-!

# The scalar field in the bulk built from its boundary value

## i. Overview

In Euclidean anti-de Sitter space of dimension `d + 1`, a scalar field of scaling dimension `Δ` is
fixed by its boundary value `φ₀`, a function on the boundary. The field at a bulk point is the
integral over the boundary points `y` of the normalised bulk-to-boundary propagator from `y` to the
bulk point, times `φ₀ y`. This file defines that field.

Near the boundary the field is `z ^ (d − Δ)` times its boundary value, where `z` is the radial
coordinate. Precisely, `z ^ (Δ − d)` times the field at the boundary position `x` tends to `φ₀ x`
as `z` goes to zero, when `Δ > d/2`. This holds for an integrable boundary value that is
continuous at `x`, and for a bounded continuous one. A constant boundary value gives the field
`z ^ (d − Δ)` times that constant.

The field transforms covariantly under translations, rotations and dilations of the boundary,
extended into the bulk. Under a dilation by `c` the field built from `φ₀ (c • y)` is
`c ^ (Δ − d)` times the field built from `φ₀`, at the rescaled bulk point. So the boundary value
has scaling dimension `d − Δ`.

## ii. Key results

- `EuclideanAdS.scalarBulkField` : the field in the bulk built from a boundary value.
- `EuclideanAdS.tendsto_rpow_mul_scalarBulkField` : its behaviour near the boundary, for an
  integrable boundary value.
- `EuclideanAdS.tendsto_rpow_mul_scalarBulkField_of_bounded` : its behaviour near the boundary,
  for a bounded continuous boundary value.
- `EuclideanAdS.scalarBulkField_comp_smul` : its covariance under dilations.

## iii. Table of contents

- A. The field in the bulk
- B. Covariance under translations, rotations and dilations
- C. The field near the boundary

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (10), the behaviour of the field near the
  boundary, (12), the delta function on the boundary, (13), the field built from its boundary
  value, and (15), the scaling dimension of the boundary value.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace EuclideanAdS

variable {d : ℕ} {Δ z : ℝ} {x : Space d} {φ₀ : Space d → ℝ}

/-!

## A. The field in the bulk

-/

/-- The scalar field of scaling dimension `Δ` in the bulk of Euclidean anti-de Sitter space built
from its boundary value `φ₀`, in any boundary dimension `d`. At a bulk point it is the integral
over the boundary points of the normalised bulk-to-boundary propagator to that bulk point times
the boundary value. The first component of the bulk point is its radial coordinate and the second
is its boundary position. If the integral diverges Lean returns zero. -/
def scalarBulkField (Δ : ℝ) (φ₀ : Space d → ℝ) (p : ℝ × Space d) : ℝ :=
  ∫ y, normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y

lemma scalarBulkField_eq (Δ : ℝ) (φ₀ : Space d → ℝ) (p : ℝ × Space d) :
    scalarBulkField Δ φ₀ p = ∫ y, normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y := rfl

/-- The scalar field in the bulk built from a multiple of a boundary value is that multiple of the
field built from the boundary value. -/
lemma scalarBulkField_const_mul (c : ℝ) (Δ : ℝ) (φ₀ : Space d → ℝ) (p : ℝ × Space d) :
    scalarBulkField Δ (fun y => c * φ₀ y) p = c * scalarBulkField Δ φ₀ p := by
  simp only [scalarBulkField_eq, mul_left_comm _ c, integral_const_mul]

/-- The scalar field in the bulk built from a constant boundary value is that constant times the
radial coordinate to the power of the boundary dimension minus the scaling dimension, when the
scaling dimension exceeds half the dimension of the boundary. -/
lemma scalarBulkField_const (hΔ : d / 2 < Δ) (c : ℝ) (x : Space d) (hz : 0 < z) :
    scalarBulkField Δ (fun _ => c) (z, x) = c * z ^ (d - Δ) := by
  simp only [scalarBulkField_eq, normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x]
  rw [integral_mul_const, integral_normalizedScalarBulkToBoundaryPropagator hΔ x hz, mul_comm]

/-- The scalar field in the bulk built from a boundary value that is nowhere negative is not
negative, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma scalarBulkField_nonneg (hΔ : d / 2 < Δ) (hφ : ∀ y, 0 ≤ φ₀ y) (x : Space d) (hz : 0 < z) :
    0 ≤ scalarBulkField Δ φ₀ (z, x) :=
  integral_nonneg fun y =>
    mul_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le (hφ y)

/-!

## B. Covariance under translations, rotations and dilations

-/

/-- The scalar field in the bulk built from a translated boundary value is the field built from
the boundary value, at the translated bulk point. -/
lemma scalarBulkField_comp_add (Δ : ℝ) (φ₀ : Space d → ℝ) (a : Space d) (z : ℝ) (x : Space d) :
    scalarBulkField Δ (fun y => φ₀ (y + a)) (z, x) = scalarBulkField Δ φ₀ (z, x + a) := by
  rw [scalarBulkField_eq, scalarBulkField_eq]
  refine Eq.trans ?_ (integral_add_right_eq_self
    (fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x + a) * φ₀ y) a)
  simp only [normalizedScalarBulkToBoundaryPropagator_add]

/-- The scalar field in the bulk built from a rotated or reflected boundary value is the field
built from the boundary value, at the rotated or reflected bulk point. -/
lemma scalarBulkField_comp_linearIsometryEquiv (Δ : ℝ) (φ₀ : Space d → ℝ)
    (R : Space d ≃ₗᵢ[ℝ] Space d) (z : ℝ) (x : Space d) :
    scalarBulkField Δ (fun y => φ₀ (R y)) (z, x) = scalarBulkField Δ φ₀ (z, R x) := by
  rw [scalarBulkField_eq, scalarBulkField_eq]
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, R x) * φ₀ y)
  simp only [normalizedScalarBulkToBoundaryPropagator_linearIsometryEquiv]

/-- The scalar field in the bulk built from a rescaled boundary value is the field built from the
boundary value at the rescaled bulk point, times the scale factor to the power of the scaling
dimension minus the boundary dimension. -/
lemma scalarBulkField_comp_smul (Δ : ℝ) (φ₀ : Space d → ℝ) {c : ℝ} {p : ℝ × Space d}
    (hc : 0 < c) (hz : 0 ≤ p.1) :
    scalarBulkField Δ (fun y => φ₀ (c • y)) p = c ^ (Δ - d) * scalarBulkField Δ φ₀ (c • p) := by
  have hs := Measure.integral_comp_smul (volume : Measure (Space d))
    (fun y => normalizedScalarBulkToBoundaryPropagator Δ y (c • p) * φ₀ y) c
  rw [Space.finrank_eq_dim, abs_of_pos (inv_pos.mpr (pow_pos hc d)), smul_eq_mul] at hs
  rw [scalarBulkField_eq, scalarBulkField_eq, rpow_sub hc, rpow_natCast, div_eq_mul_inv, mul_assoc,
    ← hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hΔ : c ^ Δ ≠ 0 := (rpow_pos_of_pos hc Δ).ne'
  dsimp only
  rw [normalizedScalarBulkToBoundaryPropagator_smul hc hz, rpow_neg hc.le]
  field_simp

/-!

## C. The field near the boundary

-/

/-- As the radial coordinate goes to zero, the scalar field in the bulk built from an integrable
boundary value, times the radial coordinate to the power of the scaling dimension minus the
boundary dimension, tends to the boundary value at a boundary position where the boundary value is
continuous, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma tendsto_rpow_mul_scalarBulkField (hΔ : d / 2 < Δ) (hφ : Integrable φ₀)
    (hx : ContinuousAt φ₀ x) :
    Tendsto (fun z => z ^ (Δ - d) * scalarBulkField Δ φ₀ (z, x)) (𝓝[>] 0) (𝓝 (φ₀ x)) := by
  refine (tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul hΔ hφ hx).congr
    fun z => ?_
  simp only [scalarBulkField_eq, normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x, mul_assoc,
    integral_const_mul]

/-- As the radial coordinate goes to zero, the scalar field in the bulk built from a bounded
continuous boundary value, times the radial coordinate to the power of the scaling dimension minus
the boundary dimension, tends to the boundary value, when the scaling dimension exceeds half the
dimension of the boundary. -/
lemma tendsto_rpow_mul_scalarBulkField_of_bounded (hΔ : d / 2 < Δ) {C : ℝ} (hφ : Continuous φ₀)
    (hC : ∀ y, |φ₀ y| ≤ C) (x : Space d) :
    Tendsto (fun z => z ^ (Δ - d) * scalarBulkField Δ φ₀ (z, x)) (𝓝[>] 0) (𝓝 (φ₀ x)) := by
  refine (tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul_of_bounded hΔ hφ
    hC x).congr fun z => ?_
  simp only [scalarBulkField_eq, normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x, mul_assoc,
    integral_const_mul]

end EuclideanAdS
