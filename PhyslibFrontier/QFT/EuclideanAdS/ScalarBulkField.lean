/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.NormalizedScalarBulkToBoundaryPropagator
public import Mathlib.Analysis.Calculus.ParametricIntegral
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

The integral over the boundary converges at every bulk point when `Δ > d/2` and the boundary value
is integrable, or bounded and measurable. Where it converges the field is additive in the boundary
value and continuous in the bulk point. A boundary value bounded by a constant gives a field
bounded by that constant times `z ^ (d − Δ)`.

Where the integral converges the field is also twice differentiable in the bulk. Its radial
derivative, its second radial derivative, its first and second derivatives along the boundary and
its flat Laplacian along the boundary are the integrals over the boundary of the same derivatives
of the normalised propagator, times the boundary value.

So the anti-de Sitter Laplacian of the field is the integral over the boundary of the anti-de
Sitter Laplacian of the normalised propagator, times the boundary value. The field therefore
solves the Klein–Gordon equation wherever the integral converges, because the normalised
propagator does. The squared mass `massSq` is fixed by `massSq * radius² = Δ (Δ − d)`, where
`radius` is the anti-de Sitter radius.

## ii. Key results

- `EuclideanAdS.scalarBulkField` : the field in the bulk built from a boundary value.
- `EuclideanAdS.scalarBulkField_add` : the field is additive in the boundary value.
- `EuclideanAdS.abs_scalarBulkField_le` : the bound on the field built from a bounded boundary
  value.
- `EuclideanAdS.continuousAt_scalarBulkField` : the field is continuous in the bulk.
- `EuclideanAdS.hasDerivAt_scalarBulkField` : its radial derivative.
- `EuclideanAdS.hasDerivAt_deriv_scalarBulkField` : its second radial derivative.
- `EuclideanAdS.hasFDerivAt_scalarBulkField` : its derivative along the boundary.
- `EuclideanAdS.hasFDerivAt_fderiv_scalarBulkField_apply` : its second derivative along the
  boundary.
- `EuclideanAdS.laplacian_scalarBulkField` : its flat Laplacian along the boundary.
- `EuclideanAdS.laplaceBeltrami_scalarBulkField_eq_integral` : its anti-de Sitter Laplacian as an
  integral over the boundary.
- `EuclideanAdS.laplaceBeltrami_scalarBulkField_sub_mul_eq_zero` : its Klein–Gordon equation.
- `EuclideanAdS.tendsto_rpow_mul_scalarBulkField` : its behaviour near the boundary, for an
  integrable boundary value.
- `EuclideanAdS.tendsto_rpow_mul_scalarBulkField_of_bounded` : its behaviour near the boundary,
  for a bounded continuous boundary value.
- `EuclideanAdS.scalarBulkField_comp_smul` : its covariance under dilations.

## iii. Table of contents

- A. The field in the bulk
- B. Covariance under translations, rotations and dilations
- C. The field near the boundary
- D. Linearity and bounds in the boundary value
- E. Continuity in the bulk
- F. Derivatives in the bulk
- G. The Klein–Gordon equation

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (9), the wave equation of the field, (10),
  the behaviour of the field near the boundary, (12), the delta function on the boundary, (13),
  the field built from its boundary value, and (15), the scaling dimension of the boundary value.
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

/-!

## D. Linearity and bounds in the boundary value

-/

/-- The scalar field in the bulk built from the vanishing boundary value vanishes. -/
@[simp]
lemma scalarBulkField_zero (Δ : ℝ) (p : ℝ × Space d) :
    scalarBulkField Δ (fun _ => 0) p = 0 := by
  simp only [scalarBulkField_eq, mul_zero, integral_zero]

/-- The scalar field in the bulk built from minus a boundary value is minus the field built from
the boundary value. -/
lemma scalarBulkField_neg (Δ : ℝ) (φ₀ : Space d → ℝ) (p : ℝ × Space d) :
    scalarBulkField Δ (fun y => -φ₀ y) p = -scalarBulkField Δ φ₀ p := by
  simp only [scalarBulkField_eq, mul_neg, integral_neg]

/-- The scalar field in the bulk built from the sum of two boundary values is the sum of the
fields built from each, at a bulk point where both integrals over the boundary converge. -/
lemma scalarBulkField_add {φ₁ φ₂ : Space d → ℝ} {p : ℝ × Space d}
    (h₁ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₁ y)
    (h₂ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₂ y) :
    scalarBulkField Δ (fun y => φ₁ y + φ₂ y) p =
      scalarBulkField Δ φ₁ p + scalarBulkField Δ φ₂ p := by
  simp only [scalarBulkField_eq, mul_add]
  exact integral_add h₁ h₂

/-- The scalar field in the bulk built from the difference of two boundary values is the
difference of the fields built from each, at a bulk point where both integrals over the boundary
converge. -/
lemma scalarBulkField_sub {φ₁ φ₂ : Space d → ℝ} {p : ℝ × Space d}
    (h₁ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₁ y)
    (h₂ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₂ y) :
    scalarBulkField Δ (fun y => φ₁ y - φ₂ y) p =
      scalarBulkField Δ φ₁ p - scalarBulkField Δ φ₂ p := by
  simp only [scalarBulkField_eq, mul_sub]
  exact integral_sub h₁ h₂

/-- The scalar field in the bulk is monotone in its boundary value, at a bulk point where the
integrals over the boundary converge, when the scaling dimension exceeds half the dimension of the
boundary. -/
lemma scalarBulkField_mono (hΔ : d / 2 < Δ) {φ₁ φ₂ : Space d → ℝ} {p : ℝ × Space d}
    (hz : 0 < p.1)
    (h₁ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₁ y)
    (h₂ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₂ y)
    (h : ∀ y, φ₁ y ≤ φ₂ y) : scalarBulkField Δ φ₁ p ≤ scalarBulkField Δ φ₂ p :=
  integral_mono h₁ h₂ fun y =>
    mul_le_mul_of_nonneg_left (h y) (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le

/-- The scalar field in the bulk built from a boundary value bounded in absolute value by a
constant is bounded in absolute value by that constant times the radial coordinate to the power of
the boundary dimension minus the scaling dimension, when the scaling dimension exceeds half the
dimension of the boundary. -/
lemma abs_scalarBulkField_le (hΔ : d / 2 < Δ) {C : ℝ} (hC : ∀ y, |φ₀ y| ≤ C) (x : Space d)
    (hz : 0 < z) : |scalarBulkField Δ φ₀ (z, x)| ≤ C * z ^ (d - Δ) := by
  have hK (y : Space d) : 0 ≤ normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
    (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le
  rw [← scalarBulkField_const hΔ C x hz, scalarBulkField_eq, scalarBulkField_eq]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun y => abs_nonneg _)
    ((integrable_normalizedScalarBulkToBoundaryPropagator_left hΔ x hz).mul_const C)
    (ae_of_all _ fun y => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (hK y)]
  exact mul_le_mul_of_nonneg_left (hC y) (hK y)

/-!

## E. Continuity in the bulk

-/

/-- The scalar field in the bulk is continuous at a bulk point where the integral over the
boundary that defines it converges, when the scaling dimension exceeds half the dimension of the
boundary. -/
lemma continuousAt_scalarBulkField (hΔ : d / 2 < Δ) {p : ℝ × Space d} (hz : 0 < p.1)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y) :
    ContinuousAt (scalarBulkField Δ φ₀) p := by
  have hpos : ∀ᶠ q : ℝ × Space d in 𝓝 p, 0 < q.1 :=
    (continuous_fst.tendsto p).eventually (eventually_gt_nhds hz)
  have h : scalarBulkField Δ φ₀ =
      fun q => ∫ y, normalizedScalarBulkToBoundaryPropagator Δ y q * φ₀ y :=
    funext (scalarBulkField_eq Δ φ₀)
  rw [h]
  refine continuousAt_of_dominated
    (bound := fun y => 5 ^ Δ * ‖normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y‖)
    ?_ ?_ (hφ.norm.const_mul _) (ae_of_all _ fun y =>
      (continuousAt_normalizedScalarBulkToBoundaryPropagator Δ y hz).mul continuousAt_const)
  · filter_upwards [hpos] with q hq
    exact ((integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff hΔ hz hq).mp
      hφ).aestronglyMeasurable
  · filter_upwards [hpos, eventually_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ hz]
      with q hq hq5
    refine ae_of_all _ fun y => ?_
    have hK : 0 < normalizedScalarBulkToBoundaryPropagator Δ y (p.1, p.2) :=
      normalizedScalarBulkToBoundaryPropagator_pos hΔ hz
    have hK' : 0 < normalizedScalarBulkToBoundaryPropagator Δ y (q.1, q.2) :=
      normalizedScalarBulkToBoundaryPropagator_pos hΔ hq
    rw [norm_mul, norm_mul, ← mul_assoc, norm_of_nonneg hK'.le, norm_of_nonneg hK.le]
    exact mul_le_mul_of_nonneg_right (hq5 y) (norm_nonneg _)

/-- The scalar field in the bulk built from an integrable boundary value is continuous in the
bulk, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma continuousOn_scalarBulkField (hΔ : d / 2 < Δ) (hφ : Integrable φ₀) :
    ContinuousOn (scalarBulkField Δ φ₀) {p | 0 < p.1} := fun p hp =>
  (continuousAt_scalarBulkField hΔ hp
    (integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ hφ p.2 hp)).continuousWithinAt

/-- The scalar field in the bulk built from a bounded measurable boundary value is continuous in
the bulk, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma continuousOn_scalarBulkField_of_bounded (hΔ : d / 2 < Δ) {C : ℝ}
    (hφ : AEStronglyMeasurable φ₀) (hC : ∀ y, |φ₀ y| ≤ C) :
    ContinuousOn (scalarBulkField Δ φ₀) {p | 0 < p.1} := fun p hp =>
  (continuousAt_scalarBulkField hΔ hp
    (integrable_normalizedScalarBulkToBoundaryPropagator_mul_of_bounded hΔ hφ hC p.2
      hp)).continuousWithinAt

/-!

## F. Derivatives in the bulk

-/

/-- The radial derivative of the scalar field in the bulk is the integral over the boundary of the
radial derivative of the normalised bulk-to-boundary propagator times the boundary value, at a
bulk point where the integral that defines the field converges, when the scaling dimension exceeds
half the dimension of the boundary. -/
lemma hasDerivAt_scalarBulkField (hΔ : d / 2 < Δ) (hz : 0 < z)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y) :
    HasDerivAt (fun s => scalarBulkField Δ φ₀ (s, x))
      (∫ y, deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z * φ₀ y) z := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hm := aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
    (p := (z, x)) hz hφ
  simp only [scalarBulkField_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (eventually_radial_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ x hz)
    (F := fun s y => normalizedScalarBulkToBoundaryPropagator Δ y (s, x) * φ₀ y)
    (F' := fun s y => deriv (fun t => normalizedScalarBulkToBoundaryPropagator Δ y (t, x)) s * φ₀ y)
    (Eventually.of_forall fun s => (measurable_normalizedScalarBulkToBoundaryPropagator_left Δ
      (s, x)).aestronglyMeasurable.mul hm) hφ
    ((measurable_deriv_normalizedScalarBulkToBoundaryPropagator_left Δ x
      hz).aestronglyMeasurable.mul hm)
    (bound := fun y => 2 * Δ / z * 5 ^ Δ *
      ‖normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y‖)
    (ae_of_all _ fun y s hs => ?_) (hφ.norm.const_mul _) (ae_of_all _ fun y s hs => ?_)).2
  · have hs0 : 0 < s := (half_pos hz).trans hs.1
    rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_eq_abs,
      norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le, mul_assoc (2 * Δ / z)]
    refine mul_le_mul_of_nonneg_right ((abs_deriv_normalizedScalarBulkToBoundaryPropagator_le hΔ
      hs0).trans (mul_le_mul ?_ (hs.2 y) (normalizedScalarBulkToBoundaryPropagator_pos hΔ hs0).le
        (div_nonneg (mul_nonneg zero_le_two hΔ₀) hz.le))) (norm_nonneg _)
    rw [div_le_div_iff₀ hs0 hz]
    nlinarith [mul_nonneg hΔ₀ (by linarith [hs.1] : 0 ≤ 2 * s - z)]
  · exact (hasDerivAt_normalizedScalarBulkToBoundaryPropagator
      ((half_pos hz).trans hs.1)).differentiableAt.hasDerivAt.mul_const _

/-- The second radial derivative of the scalar field in the bulk is the integral over the boundary
of the second radial derivative of the normalised bulk-to-boundary propagator times the boundary
value, at a bulk point where the integral that defines the field converges, when the scaling
dimension exceeds half the dimension of the boundary. -/
lemma hasDerivAt_deriv_scalarBulkField (hΔ : d / 2 < Δ) (hz : 0 < z)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y) :
    HasDerivAt (deriv fun s => scalarBulkField Δ φ₀ (s, x))
      (∫ y, deriv (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z * φ₀ y)
      z := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hm := aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
    (p := (z, x)) hz hφ
  have hev : deriv (fun s => scalarBulkField Δ φ₀ (s, x)) =ᶠ[𝓝 z] fun s =>
      ∫ y, deriv (fun t => normalizedScalarBulkToBoundaryPropagator Δ y (t, x)) s * φ₀ y := by
    filter_upwards [eventually_gt_nhds hz] with s hs
    exact (hasDerivAt_scalarBulkField hΔ hs
      ((integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff hΔ (p := (z, x))
        (q := (s, x)) hz hs).mp hφ)).deriv
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (eventually_radial_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ x hz)
    (F := fun s y => deriv (fun t => normalizedScalarBulkToBoundaryPropagator Δ y (t, x)) s * φ₀ y)
    (F' := fun s y =>
      deriv (deriv fun t => normalizedScalarBulkToBoundaryPropagator Δ y (t, x)) s * φ₀ y) ?_
    (integrable_deriv_normalizedScalarBulkToBoundaryPropagator_mul hΔ hz hφ)
    ((measurable_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_left Δ x
      hz).aestronglyMeasurable.mul hm)
    (bound := fun y => 4 * (Δ ^ 2 + 3 * Δ) / z ^ 2 * 5 ^ Δ *
      ‖normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y‖)
    (ae_of_all _ fun y s hs => ?_) (hφ.norm.const_mul _) (ae_of_all _ fun y s hs => ?_)).2 hev
  · filter_upwards [eventually_gt_nhds hz] with s hs
    exact (measurable_deriv_normalizedScalarBulkToBoundaryPropagator_left Δ x
      hs).aestronglyMeasurable.mul hm
  · have hs0 : 0 < s := (half_pos hz).trans hs.1
    have hC : 0 ≤ Δ ^ 2 + 3 * Δ := by positivity
    rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_eq_abs,
      norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le,
      mul_assoc (4 * (Δ ^ 2 + 3 * Δ) / z ^ 2)]
    refine mul_le_mul_of_nonneg_right ((abs_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_le
      hΔ hs0).trans (mul_le_mul ?_ (hs.2 y) (normalizedScalarBulkToBoundaryPropagator_pos hΔ hs0).le
        (div_nonneg (mul_nonneg zero_le_four hC) (sq_nonneg z)))) (norm_nonneg _)
    rw [div_le_div_iff₀ (pow_pos hs0 2) (pow_pos hz 2)]
    nlinarith [mul_nonneg hC (by nlinarith [hs.1] : 0 ≤ 4 * s ^ 2 - z ^ 2)]
  · exact (hasDerivAt_deriv_normalizedScalarBulkToBoundaryPropagator
      ((half_pos hz).trans hs.1)).differentiableAt.hasDerivAt.mul_const _

/-- The derivative of the scalar field in the bulk along the boundary is the integral over the
boundary of the derivative of the normalised bulk-to-boundary propagator along the boundary times
the boundary value, at a bulk point where the integral that defines the field converges, when the
scaling dimension exceeds half the dimension of the boundary. -/
lemma hasFDerivAt_scalarBulkField (hΔ : d / 2 < Δ) (hz : 0 < z)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y) :
    HasFDerivAt (fun v => scalarBulkField Δ φ₀ (z, v))
      (∫ y, φ₀ y • fderiv ℝ (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x)
      x := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hm := aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
    (p := (z, x)) hz hφ
  simp only [scalarBulkField_eq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (eventually_boundary_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ x hz)
    (F := fun v y => normalizedScalarBulkToBoundaryPropagator Δ y (z, v) * φ₀ y)
    (F' := fun v y =>
      φ₀ y • fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v)
    (Eventually.of_forall fun v => (measurable_normalizedScalarBulkToBoundaryPropagator_left Δ
      (z, v)).aestronglyMeasurable.mul hm) hφ
    (hm.smul (continuous_fderiv_normalizedScalarBulkToBoundaryPropagator_left Δ x
      hz).aestronglyMeasurable)
    (bound := fun y => Δ / z * 5 ^ Δ *
      ‖normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y‖)
    (ae_of_all _ fun y v hv => ?_) (hφ.norm.const_mul _) (ae_of_all _ fun y v hv => ?_)
  · rw [norm_smul, norm_mul, ← mul_assoc, mul_comm,
      norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le, mul_assoc (Δ / z)]
    exact mul_le_mul_of_nonneg_right ((norm_fderiv_normalizedScalarBulkToBoundaryPropagator_le hΔ
      hz).trans (mul_le_mul_of_nonneg_left (hv y) (div_nonneg hΔ₀ hz.le))) (norm_nonneg _)
  · exact (hasFDerivAt_normalizedScalarBulkToBoundaryPropagator
      hz).differentiableAt.hasFDerivAt.mul_const (φ₀ y)

/-- The second derivative of the scalar field in the bulk along the boundary is the integral over
the boundary of the second derivative of the normalised bulk-to-boundary propagator times the
boundary value. -/
lemma hasFDerivAt_fderiv_scalarBulkField_apply (hΔ : d / 2 < Δ) (hz : 0 < z)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y)
    (w : Space d) :
    HasFDerivAt (fun v => fderiv ℝ (fun u => scalarBulkField Δ φ₀ (z, u)) v w)
      (∫ y, φ₀ y • fderiv ℝ (fun v =>
        fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w) x) x := by
  have hm := aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
    (p := (z, x)) hz hφ
  have hint (v : Space d) :
      Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, v) * φ₀ y :=
    (integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff hΔ (p := (z, x)) (q := (z, v))
      hz hz).mp hφ
  have hf : (fun v => fderiv ℝ (fun u => scalarBulkField Δ φ₀ (z, u)) v w) = fun v =>
      ∫ y, fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w * φ₀ y := by
    funext v
    rw [(hasFDerivAt_scalarBulkField hΔ hz (hint v)).fderiv, ContinuousLinearMap.integral_apply
      (integrable_smul_fderiv_normalizedScalarBulkToBoundaryPropagator hΔ hz (hint v))]
    simp only [smul_apply, smul_eq_mul, mul_comm]
  rw [hf]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (eventually_boundary_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ x hz)
    (F := fun v y =>
      fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w * φ₀ y)
    (F' := fun v y => φ₀ y • fderiv ℝ (fun v' =>
      fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v' w) v)
    (Eventually.of_forall fun v => ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (continuous_fderiv_normalizedScalarBulkToBoundaryPropagator_left Δ v
        hz)).aestronglyMeasurable.mul hm) ?_
    (hm.smul (continuous_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_left Δ x w
      hz).aestronglyMeasurable)
    (bound := fun y => (4 * Δ ^ 2 + 6 * Δ) / z ^ 2 * ‖w‖ * 5 ^ Δ *
      ‖normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y‖)
    (ae_of_all _ fun y v hv => ?_) (hφ.norm.const_mul _) (ae_of_all _ fun y v hv => ?_)
  · refine ((integrable_smul_fderiv_normalizedScalarBulkToBoundaryPropagator hΔ hz
      hφ).apply_continuousLinearMap w).congr (ae_of_all _ fun y => ?_)
    simp only [smul_apply, smul_eq_mul, mul_comm]
  · have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
    rw [norm_smul, norm_mul, ← mul_assoc, mul_comm,
      norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le,
      mul_assoc ((4 * Δ ^ 2 + 6 * Δ) / z ^ 2 * ‖w‖)]
    exact mul_le_mul_of_nonneg_right
      ((norm_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_le hΔ hz w).trans
        (mul_le_mul_of_nonneg_left (hv y) (by positivity))) (norm_nonneg _)
  · exact (hasFDerivAt_fderiv_normalizedScalarBulkToBoundaryPropagator_apply hz
      w).differentiableAt.hasFDerivAt.mul_const (φ₀ y)

/-- The flat Laplacian along the boundary of the scalar field in the bulk is the integral over the
boundary of the flat Laplacian of the normalised bulk-to-boundary propagator times the boundary
value. -/
lemma laplacian_scalarBulkField (hΔ : d / 2 < Δ) (hz : 0 < z)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * φ₀ y) :
    Space.laplacian (fun v => scalarBulkField Δ φ₀ (z, v)) x =
      ∫ y, Space.laplacian (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x *
        φ₀ y := by
  have hi (i : Fin d) :=
    integrable_smul_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply hΔ hz hφ
      (Space.basis i)
  have he (i : Fin d) (y : Space d) : (φ₀ y • fderiv ℝ (fun v => fderiv ℝ (fun u =>
      normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v (Space.basis i)) x) (Space.basis i) =
      Space.deriv i (Space.deriv i fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x *
        φ₀ y := by
    rw [smul_apply, smul_eq_mul, mul_comm, Space.deriv_eq, Space.deriv_eq_fderiv_fun]
  simp only [Space.laplacian_eq_sum_snd_deriv, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ =>
    ((hi i).apply_continuousLinearMap (Space.basis i)).congr (ae_of_all _ (he i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Space.deriv_eq, Space.deriv_eq_fderiv_fun,
    (hasFDerivAt_fderiv_scalarBulkField_apply hΔ hz hφ (Space.basis i)).fderiv,
    ContinuousLinearMap.integral_apply (hi i)]
  exact integral_congr_ae (ae_of_all _ (he i))

/-!

## G. The Klein–Gordon equation

-/

variable (A : EuclideanAdS d)

/-- The anti-de Sitter Laplacian of the scalar field in the bulk is the integral over the boundary
of the anti-de Sitter Laplacian of the normalised bulk-to-boundary propagator times the boundary
value. -/
lemma laplaceBeltrami_scalarBulkField_eq_integral (hΔ : d / 2 < Δ) {p : ℝ × Space d}
    (hz : 0 < p.1)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y) :
    A.laplaceBeltrami (scalarBulkField Δ φ₀) p =
      ∫ y, A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) p * φ₀ y := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  have hint {s : ℝ} (hs : 0 < s) :
      Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (s, x) * φ₀ y :=
    (integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff hΔ (p := (z, x)) (q := (s, x))
      hz hs).mp hφ
  have hev : deriv (fun s => scalarBulkField Δ φ₀ (s, x)) =ᶠ[𝓝 z] fun s =>
      ∫ y, deriv (fun t => normalizedScalarBulkToBoundaryPropagator Δ y (t, x)) s * φ₀ y := by
    filter_upwards [eventually_gt_nhds hz] with s hs
    exact (hasDerivAt_scalarBulkField hΔ hs (hint hs)).deriv
  have h₁ := integrable_deriv_normalizedScalarBulkToBoundaryPropagator_mul hΔ hz hφ
  have h₂ := integrable_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_mul hΔ hz hφ
  have hL := integrable_laplacian_normalizedScalarBulkToBoundaryPropagator_mul hΔ hz hφ
  have he (y : Space d) :
      A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) (z, x) * φ₀ y =
      (z ^ 2 *
        (deriv (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z * φ₀ y +
          Space.laplacian (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x * φ₀ y) +
      (1 - d) * z *
        (deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z * φ₀ y)) /
        A.radius ^ 2 := by
    rw [A.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_eq hz]
    ring
  rw [A.laplaceBeltrami_eq hz.ne'
    (by filter_upwards [eventually_gt_nhds hz] with s hs
        exact hasDerivAt_scalarBulkField hΔ hs (hint hs))
    ((hasDerivAt_deriv_scalarBulkField hΔ hz hφ).congr_of_eventuallyEq hev.symm),
    laplacian_scalarBulkField hΔ hz hφ, integral_congr_ae (ae_of_all _ he), integral_div]
  congr 1
  refine Eq.symm ((integral_add ((h₂.add hL).const_mul _) (h₁.const_mul _)).trans ?_)
  rw [integral_const_mul, integral_const_mul, integral_add' h₂ hL]

/-- The scalar field in the bulk built from a boundary value is an eigenfunction of the anti-de
Sitter Laplacian with eigenvalue `Δ (Δ − d)` over the squared anti-de Sitter radius, where `Δ` is
the scaling dimension and `d` the dimension of the boundary. -/
lemma laplaceBeltrami_scalarBulkField (hΔ : d / 2 < Δ) {p : ℝ × Space d} (hz : 0 < p.1)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y) :
    A.laplaceBeltrami (scalarBulkField Δ φ₀) p =
      Δ * (Δ - d) / A.radius ^ 2 * scalarBulkField Δ φ₀ p := by
  rw [A.laplaceBeltrami_scalarBulkField_eq_integral hΔ hz hφ, scalarBulkField_eq,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [A.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator hz, mul_assoc]

/-- The scalar field in the bulk built from a boundary value solves the Klein–Gordon equation in
anti-de Sitter space when the squared mass times the squared anti-de Sitter radius equals
`Δ (Δ − d)`, where `Δ` is the scaling dimension and `d` the dimension of the boundary. -/
lemma laplaceBeltrami_scalarBulkField_sub_mul_eq_zero (hΔ : d / 2 < Δ) {massSq : ℝ}
    {p : ℝ × Space d} (hm : massSq * A.radius ^ 2 = Δ * (Δ - d)) (hz : 0 < p.1)
    (hφ : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * φ₀ y) :
    A.laplaceBeltrami (scalarBulkField Δ φ₀) p - massSq * scalarBulkField Δ φ₀ p = 0 := by
  rw [A.laplaceBeltrami_scalarBulkField hΔ hz hφ, ← hm,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 A.radius_ne_zero), sub_self]

end EuclideanAdS
