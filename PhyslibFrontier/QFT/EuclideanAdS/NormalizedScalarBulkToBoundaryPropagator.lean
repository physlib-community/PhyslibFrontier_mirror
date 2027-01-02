/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagatorBoundaryIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
/-!

# The normalised scalar bulk-to-boundary propagator

## i. Overview

In Euclidean anti-de Sitter space of dimension `d + 1`, a scalar field of scaling dimension `Δ`
behaves near the boundary as `z ^ (d − Δ)` times its boundary value. Here `z` is the radial
coordinate. The bulk-to-boundary propagator that builds the field from its boundary value is
`(z / (z² + ‖x − y‖²))^Δ` times the constant `Γ(Δ) / (π ^ (d/2) Γ(Δ − d/2))`. This file defines
the propagator with that constant.

The constant is fixed by the integral of the propagator over the boundary position `x` of the bulk
point. With the constant, that integral is exactly `z ^ (d − Δ)` when `Δ > d/2`. As `z` goes to
zero, `z ^ (Δ − d)` times the propagator then tends to a delta function on the boundary, at the
boundary point `y`. We show this on integrable functions that are continuous at `y`, and on
bounded continuous functions. The normalised propagator still solves the Klein–Gordon equation.

For `Δ > d/2` the normalised propagator is also integrable over the boundary point `y`. It is
bounded in `y` at fixed `z > 0`, and at one bulk point it is at most a constant, independent of
`y`, times its value at another bulk point. So the propagator times a function of `y` is
integrable over `y` when the function is integrable, or bounded and measurable. If that product is
integrable at one bulk point it is integrable at all of them. These integrals build the field in
the bulk from its boundary value.

The radial derivative of the normalised propagator and its derivative along the boundary are at
most `Δ / z` times the propagator, and its second radial derivative is at most
`(Δ ^ 2 + 3 * Δ) / z ^ 2` times the propagator. Its second derivative along the boundary, with one
of the two derivatives in the direction `w`, is at most `(4 * Δ ^ 2 + 6 * Δ) / z ^ 2 * ‖w‖` times
the propagator. So the field built from a boundary value can be differentiated twice under the
integral over the boundary.

## ii. Key results

- `EuclideanAdS.normalizedScalarBulkToBoundaryPropagator` : the normalised propagator.
- `EuclideanAdS.integral_normalizedScalarBulkToBoundaryPropagator` : its integral over the
  boundary.
- `EuclideanAdS.tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul` : it tends
  to a delta function on the boundary.
- `EuclideanAdS.normalizedScalarBulkToBoundaryPropagator_le_rpow_mul` : its comparison at two bulk
  points, uniform in the boundary point.
- `EuclideanAdS.integrable_normalizedScalarBulkToBoundaryPropagator_mul` : it is integrable over
  the boundary point against an integrable function.
- `EuclideanAdS.integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff` : that integrability
  does not depend on the bulk point.
- `EuclideanAdS.abs_deriv_normalizedScalarBulkToBoundaryPropagator_le` : the bound on its radial
  derivative.
- `EuclideanAdS.abs_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_le` : the bound on its
  second radial derivative.
- `EuclideanAdS.norm_fderiv_normalizedScalarBulkToBoundaryPropagator_le` : the bound on its
  derivative along the boundary.
- `EuclideanAdS.norm_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_le` : the bound
  on its second derivative along the boundary.
- `EuclideanAdS.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator` : it is an eigenfunction
  of the anti-de Sitter Laplacian.
- `EuclideanAdS.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_sub_mul_eq_zero` : its
  Klein–Gordon equation.

## iii. Table of contents

- A. The normalised propagator
- B. The integral over the boundary
- C. The delta function on the boundary
- D. Derivatives in the bulk point
- E. The Klein–Gordon equation

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (11), the propagator with its
  normalisation constant, and (12), its behaviour near the boundary.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter InnerProductSpace
open scoped Topology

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

/-- The normalised bulk-to-boundary propagator is unchanged when the boundary point and the
boundary position of the bulk point are exchanged. -/
lemma normalizedScalarBulkToBoundaryPropagator_comm (Δ : ℝ) (y : Space d) (z : ℝ) (x : Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ y (z, x) =
      normalizedScalarBulkToBoundaryPropagator Δ x (z, y) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_comm,
    normalizedScalarBulkToBoundaryPropagator_eq]

/-- The normalised bulk-to-boundary propagator is unchanged when the bulk and boundary points are
translated together. -/
lemma normalizedScalarBulkToBoundaryPropagator_add (a : Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ (y + a) (z, x + a) =
      normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_add,
    normalizedScalarBulkToBoundaryPropagator_eq]

/-- The normalised bulk-to-boundary propagator is unchanged when the bulk and boundary points are
rotated or reflected together. -/
lemma normalizedScalarBulkToBoundaryPropagator_linearIsometryEquiv (R : Space d ≃ₗᵢ[ℝ] Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ (R y) (z, R x) =
      normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq,
    scalarBulkToBoundaryPropagator_linearIsometryEquiv, normalizedScalarBulkToBoundaryPropagator_eq]

/-- Under a common rescaling of the bulk and boundary points the normalised bulk-to-boundary
propagator has weight minus the scaling dimension `Δ`. -/
lemma normalizedScalarBulkToBoundaryPropagator_smul {c : ℝ} {p : ℝ × Space d} (hc : 0 < c)
    (hz : 0 ≤ p.1) :
    normalizedScalarBulkToBoundaryPropagator Δ (c • y) (c • p) =
      c ^ (-Δ) * normalizedScalarBulkToBoundaryPropagator Δ y p := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_smul hc hz,
    mul_left_comm, normalizedScalarBulkToBoundaryPropagator_eq]

@[fun_prop]
lemma measurable_normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) :
    Measurable (normalizedScalarBulkToBoundaryPropagator Δ y) :=
  (measurable_scalarBulkToBoundaryPropagator Δ y).const_mul _

@[fun_prop]
lemma measurable_normalizedScalarBulkToBoundaryPropagator_left (Δ : ℝ) (p : ℝ × Space d) :
    Measurable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  simp only [normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x]
  fun_prop

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate is
continuous in the boundary point. -/
lemma continuous_normalizedScalarBulkToBoundaryPropagator_left (Δ : ℝ) {p : ℝ × Space d}
    (hz : 0 < p.1) : Continuous fun y => normalizedScalarBulkToBoundaryPropagator Δ y p :=
  continuous_const.mul (continuous_scalarBulkToBoundaryPropagator_left Δ hz)

/-- The normalised bulk-to-boundary propagator is continuous in the bulk point, at positive
radial coordinate. -/
lemma continuousAt_normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d)
    {p : ℝ × Space d} (hz : 0 < p.1) :
    ContinuousAt (normalizedScalarBulkToBoundaryPropagator Δ y) p := by
  have h : normalizedScalarBulkToBoundaryPropagator Δ y = fun q =>
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y q :=
    funext (normalizedScalarBulkToBoundaryPropagator_eq Δ y)
  rw [h]
  exact continuousAt_const.mul (continuousAt_scalarBulkToBoundaryPropagator Δ y hz)

/-- The normalised bulk-to-boundary propagator is at most its normalisation constant times the
radial coordinate of the bulk point to the power minus the scaling dimension, when the scaling
dimension exceeds half the dimension of the boundary. -/
lemma normalizedScalarBulkToBoundaryPropagator_le_mul_rpow_neg (hΔ : d / 2 < Δ) (hz : 0 < z) :
    normalizedScalarBulkToBoundaryPropagator Δ y (z, x) ≤
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * z ^ (-Δ) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  rw [normalizedScalarBulkToBoundaryPropagator_eq]
  exact mul_le_mul_of_nonneg_left (scalarBulkToBoundaryPropagator_le_rpow_neg hΔ₀.le hz)
    (div_nonneg (Gamma_pos_of_pos hΔ₀).le
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le))

/-- The normalised bulk-to-boundary propagator at one bulk point is at most a constant times the
normalised propagator from the same boundary point at another bulk point, when the scaling
dimension exceeds half the dimension of the boundary, and the constant is the same for every
boundary point. -/
lemma normalizedScalarBulkToBoundaryPropagator_le_rpow_mul {z' : ℝ} {x' : Space d}
    (hΔ : d / 2 < Δ) (hz : 0 < z) (hz' : 0 < z') :
    normalizedScalarBulkToBoundaryPropagator Δ y (z', x') ≤
      (2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z')) ^ Δ *
        normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  rw [normalizedScalarBulkToBoundaryPropagator_eq, normalizedScalarBulkToBoundaryPropagator_eq,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalarBulkToBoundaryPropagator_le_rpow_mul hΔ₀.le hz hz')
    (div_nonneg (Gamma_pos_of_pos hΔ₀).le
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le))

/-- At every bulk point close enough to a given one of positive radial coordinate, the normalised
bulk-to-boundary propagator is at most `5 ^ Δ` times the propagator from the same boundary point
at the given bulk point, when the scaling dimension `Δ` exceeds half the dimension of the
boundary. -/
lemma eventually_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul (hΔ : d / 2 < Δ)
    {p : ℝ × Space d} (hz : 0 < p.1) :
    ∀ᶠ q in 𝓝 p, ∀ y, normalizedScalarBulkToBoundaryPropagator Δ y q ≤
      5 ^ Δ * normalizedScalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  have hpos : ∀ᶠ q : ℝ × Space d in 𝓝 (z, x), 0 < q.1 :=
    (continuous_fst.tendsto (z, x)).eventually (eventually_gt_nhds hz)
  have hconst : ∀ᶠ q : ℝ × Space d in 𝓝 (z, x),
      2 * (z ^ 2 + q.1 ^ 2 + ‖x - q.2‖ ^ 2) / (z * q.1) < 5 := by
    have hc : ContinuousAt (fun q : ℝ × Space d =>
        2 * (z ^ 2 + q.1 ^ 2 + ‖x - q.2‖ ^ 2) / (z * q.1)) (z, x) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hz hz).ne'
    refine hc.eventually (eventually_lt_nhds ?_)
    dsimp only
    rw [sub_self, norm_zero, div_lt_iff₀ (mul_pos hz hz)]
    nlinarith [mul_pos hz hz]
  filter_upwards [hpos, hconst] with q hq hq5 y
  refine (normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ hz hq).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow ?_ hq5.le ?_)
      (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le)
  · exact div_nonneg (by positivity) (mul_pos hz hq).le
  · exact le_trans (by positivity) hΔ.le

lemma eventually_radial_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul (hΔ : d / 2 < Δ)
    (x : Space d) (hz : 0 < z) :
    ∀ᶠ s in 𝓝 z, z / 2 < s ∧ ∀ y, normalizedScalarBulkToBoundaryPropagator Δ y (s, x) ≤
      5 ^ Δ * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
  (eventually_gt_nhds (half_lt_self hz)).and (((Continuous.prodMk_left x).tendsto z).eventually
    (eventually_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ (p := (z, x)) hz))

lemma eventually_boundary_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul (hΔ : d / 2 < Δ)
    (x : Space d) (hz : 0 < z) :
    ∀ᶠ v in 𝓝 x, ∀ y, normalizedScalarBulkToBoundaryPropagator Δ y (z, v) ≤
      5 ^ Δ * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
  ((Continuous.prodMk_right z).tendsto x).eventually
    (eventually_normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ (p := (z, x)) hz)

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

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate is
integrable over the boundary point, when the scaling dimension exceeds half the dimension of the
boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_left (hΔ : d / 2 < Δ) (x : Space d)
    (hz : 0 < z) : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  simpa only [normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x] using
    integrable_normalizedScalarBulkToBoundaryPropagator hΔ x hz

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate,
times an integrable function of the boundary point, is integrable over the boundary point, when
the scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hf : Integrable f) (x : Space d) (hz : 0 < z) :
    Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y :=
  hf.bdd_mul (c := Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * z ^ (-Δ))
    (measurable_normalizedScalarBulkToBoundaryPropagator_left Δ (z, x)).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le]
      exact normalizedScalarBulkToBoundaryPropagator_le_mul_rpow_neg hΔ hz)

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate,
times a bounded measurable function of the boundary point, is integrable over the boundary point,
when the scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_mul_of_bounded (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f) (hC : ∀ y, |f y| ≤ C) (x : Space d)
    (hz : 0 < z) :
    Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y :=
  (integrable_normalizedScalarBulkToBoundaryPropagator_left hΔ x hz).mul_bdd hf (ae_of_all _ hC)

/-- The normalised bulk-to-boundary propagator times a function of the boundary point is
integrable over the boundary point at one bulk point exactly when it is at any other, when the
scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} {p q : ℝ × Space d} (hp : 0 < p.1) (hq : 0 < q.1) :
    Integrable (fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * f y) ↔
      Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y q * f y := by
  have key {p q : ℝ × Space d} (hp : 0 < p.1) (hq : 0 < q.1)
      (h : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * f y) :
      Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y q * f y := by
    obtain ⟨z, x⟩ := p
    obtain ⟨z', x'⟩ := q
    have hK (y : Space d) : 0 < normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
      normalizedScalarBulkToBoundaryPropagator_pos hΔ hp
    have hK' (y : Space d) : 0 < normalizedScalarBulkToBoundaryPropagator Δ y (z', x') :=
      normalizedScalarBulkToBoundaryPropagator_pos hΔ hq
    refine (h.bdd_mul (c := (2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z')) ^ Δ)
      (f := fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z', x') /
        normalizedScalarBulkToBoundaryPropagator Δ y (z, x))
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)).congr
      (ae_of_all _ fun y => ?_)
    · rw [norm_of_nonneg (div_pos (hK' y) (hK y)).le, div_le_iff₀ (hK y)]
      exact normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ hp hq
    · dsimp only
      rw [← mul_assoc, div_mul_cancel₀ _ (hK y).ne']
  exact ⟨key hp hq, key hq hp⟩

lemma aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul
    (hΔ : d / 2 < Δ) {f : Space d → ℝ} {p : ℝ × Space d} (hz : 0 < p.1)
    (hf : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * f y) :
    AEStronglyMeasurable f := by
  refine ((measurable_normalizedScalarBulkToBoundaryPropagator_left Δ
    p).inv.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr (ae_of_all _ fun y => ?_)
  exact inv_mul_cancel_left₀ (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).ne' _

/-!

## C. The delta function on the boundary

-/

/-- The normalised bulk-to-boundary propagator at radial coordinate `z`, times `z` to the power of
the scaling dimension minus the boundary dimension, is the inverse of `z` to the power of the
boundary dimension times the propagator from the origin at unit radial coordinate, with the
separation on the boundary measured in units of `z`. -/
lemma rpow_mul_normalizedScalarBulkToBoundaryPropagator (hz : 0 < z) :
    z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) =
      z⁻¹ ^ d * normalizedScalarBulkToBoundaryPropagator Δ 0 (1, z⁻¹ • (x - y)) := by
  have h : z ^ Δ ≠ 0 := (rpow_pos_of_pos hz Δ).ne'
  rw [normalizedScalarBulkToBoundaryPropagator_eq, normalizedScalarBulkToBoundaryPropagator_eq,
    scalarBulkToBoundaryPropagator_eq_rpow_neg_mul hz, rpow_sub hz, rpow_neg hz.le, rpow_natCast,
    inv_pow]
  field_simp

/-- The normalised bulk-to-boundary propagator at unit radial coordinate falls off along the
boundary faster than the inverse of the distance from its boundary point to the power of the
boundary dimension, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma tendsto_norm_pow_mul_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) :
    Tendsto (fun u : Space d => ‖u‖ ^ d * normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u))
      (Bornology.cobounded (Space d)) (𝓝 0) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  have hc : 0 ≤ Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) :=
    div_nonneg (Gamma_pos_of_pos hΔ₀).le
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le)
  have hr : Tendsto (fun r : ℝ => Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) *
      r ^ (-(2 * Δ - d))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 2 * Δ - d by linarith)).const_mul
      (Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)))
  refine squeeze_zero' (Eventually.of_forall fun u => mul_nonneg (by positivity)
    (normalizedScalarBulkToBoundaryPropagator_pos hΔ one_pos).le) ?_
    (hr.comp tendsto_norm_cobounded_atTop)
  filter_upwards [(tendsto_norm_cobounded_atTop (E := Space d)).eventually_gt_atTop 0] with u hu
  have hle : (1 / (1 ^ 2 + ‖u - 0‖ ^ 2)) ^ Δ ≤ (‖u‖ ^ 2)⁻¹ ^ Δ := by
    rw [sub_zero, one_div]
    exact rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖u‖]))
      hΔ₀.le
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_eq,
    Function.comp_apply, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_) hc
  rw [inv_rpow (by positivity), ← rpow_natCast ‖u‖ 2, ← rpow_mul hu.le, ← rpow_neg hu.le,
    ← rpow_natCast ‖u‖ d, ← rpow_add hu]
  congr 1
  push_cast
  ring

/-- Near the boundary the normalised bulk-to-boundary propagator, times the radial coordinate to
the power of the scaling dimension minus the boundary dimension, acts as a delta function at its
boundary point on integrable functions that are continuous there, when the scaling dimension
exceeds half the dimension of the boundary. -/
lemma tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hf : Integrable f) (hy : ContinuousAt f y) :
    Tendsto (fun z => ∫ x, z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f x)
      (𝓝[>] 0) (𝓝 (f y)) := by
  have h := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure (Space d)))
    (φ := fun u => normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u))
    (fun u => (normalizedScalarBulkToBoundaryPropagator_pos hΔ one_pos).le)
    (by rw [integral_normalizedScalarBulkToBoundaryPropagator hΔ 0 one_pos, one_rpow])
    (by simpa only [Space.finrank_eq_dim] using
      tendsto_norm_pow_mul_normalizedScalarBulkToBoundaryPropagator hΔ) hf hy
  refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Space.finrank_eq_dim, smul_eq_mul]
  rw [normalizedScalarBulkToBoundaryPropagator_comm Δ y z x,
    rpow_mul_normalizedScalarBulkToBoundaryPropagator hz]

/-- Near the boundary the normalised bulk-to-boundary propagator, times the radial coordinate to
the power of the scaling dimension minus the boundary dimension, acts as a delta function at its
boundary point on bounded continuous functions, when the scaling dimension exceeds half the
dimension of the boundary. -/
lemma tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul_of_bounded
    (hΔ : d / 2 < Δ) {f : Space d → ℝ} {C : ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (y : Space d) :
    Tendsto (fun z => ∫ x, z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f x)
      (𝓝[>] 0) (𝓝 (f y)) := by
  have hK (u : Space d) : 0 < normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) :=
    normalizedScalarBulkToBoundaryPropagator_pos hΔ one_pos
  have hlim : Tendsto (fun z : ℝ => ∫ u : Space d,
      normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) * f (y + z • u)) (𝓝[>] 0)
      (𝓝 (∫ u : Space d, normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) * f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) * C)
      (Eventually.of_forall fun z => Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ae_of_all _ fun u => ?_)
      ((integrable_normalizedScalarBulkToBoundaryPropagator hΔ 0 one_pos).mul_const C)
      (ae_of_all _ fun u => ?_)
    · rw [norm_mul, norm_of_nonneg (hK u).le]
      exact mul_le_mul_of_nonneg_left (hC _) (hK u).le
    · refine (((hf.tendsto' (y + (0 : ℝ) • u) (f y) (by rw [zero_smul, add_zero])).comp
        (Continuous.tendsto (by fun_prop) 0)).mono_left nhdsWithin_le_nhds).const_mul _
  rw [integral_mul_const, integral_normalizedScalarBulkToBoundaryPropagator hΔ 0 one_pos,
    one_rpow, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : (0 : ℝ) < z := hz
  have hs := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x =>
    z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, y + x) * f (y + x)) z
  rw [Space.finrank_eq_dim, abs_of_pos (inv_pos.mpr (pow_pos hz0 d)), smul_eq_mul] at hs
  rw [← integral_add_left_eq_self y (μ := (volume : Measure (Space d)))
    (f := fun x => z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f x),
    ← mul_right_inj' (inv_ne_zero (pow_pos hz0 d).ne'), ← hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [rpow_mul_normalizedScalarBulkToBoundaryPropagator hz0, add_sub_cancel_left,
    inv_smul_smul₀ hz0.ne', inv_pow, mul_assoc]

/-!

## D. Derivatives in the bulk point

-/

/-- The normalised bulk-to-boundary propagator is differentiable in the radial coordinate at
positive radial coordinate, with derivative the scaling dimension times the propagator times a
rational function of the radial coordinate and the boundary separation. -/
lemma hasDerivAt_normalizedScalarBulkToBoundaryPropagator (hz : 0 < z) :
    HasDerivAt (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x))
      (Δ * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) *
        (z⁻¹ - 2 * z / (z ^ 2 + ‖x - y‖ ^ 2))) z := by
  refine ((hasDerivAt_scalarBulkToBoundaryPropagator hz).const_mul
    (Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)))).congr_deriv ?_
  rw [normalizedScalarBulkToBoundaryPropagator_eq]
  ring

/-- The radial derivative of the normalised bulk-to-boundary propagator is at most, in absolute
value, the propagator times the scaling dimension over the radial coordinate, when the scaling
dimension exceeds half the dimension of the boundary. -/
lemma abs_deriv_normalizedScalarBulkToBoundaryPropagator_le (hΔ : d / 2 < Δ) (hz : 0 < z) :
    |deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z| ≤
      Δ / z * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hK := (normalizedScalarBulkToBoundaryPropagator_pos (y := y) (x := x) hΔ hz).le
  have ht : 0 < (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ := by positivity
  have ht' : z * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ ≤ z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith [sq_nonneg ‖x - y‖]
  have hw : |z⁻¹ - 2 * z / (z ^ 2 + ‖x - y‖ ^ 2)| ≤ z⁻¹ := by
    rw [abs_le, div_eq_mul_inv]
    constructor <;> nlinarith [mul_pos hz ht]
  rw [(hasDerivAt_normalizedScalarBulkToBoundaryPropagator hz).deriv, abs_mul, abs_mul,
    abs_of_nonneg hΔ₀, abs_of_nonneg hK]
  refine (mul_le_mul_of_nonneg_left hw (mul_nonneg hΔ₀ hK)).trans_eq ?_
  ring

@[fun_prop]
lemma measurable_deriv_normalizedScalarBulkToBoundaryPropagator_left (Δ : ℝ) (x : Space d)
    (hz : 0 < z) :
    Measurable fun y => deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z := by
  simp only [(hasDerivAt_normalizedScalarBulkToBoundaryPropagator hz).deriv]
  fun_prop

/-- The radial derivative of the normalised bulk-to-boundary propagator times a function of the
boundary point is integrable over the boundary point when the propagator times that function is,
when the scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_deriv_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hz : 0 < z)
    (hf : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y) :
    Integrable fun y =>
      deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z * f y := by
  refine (hf.norm.const_mul (Δ / z)).mono'
    ((measurable_deriv_normalizedScalarBulkToBoundaryPropagator_left Δ x
      hz).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
        (p := (z, x)) hz hf)) (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_eq_abs,
    norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le]
  exact mul_le_mul_of_nonneg_right (abs_deriv_normalizedScalarBulkToBoundaryPropagator_le hΔ hz)
    (norm_nonneg _)

/-- The radial derivative of the normalised bulk-to-boundary propagator is itself differentiable in
the radial coordinate at positive radial coordinate, with derivative the propagator times a
rational function of the scaling dimension, the radial coordinate and the boundary separation. -/
lemma hasDerivAt_deriv_normalizedScalarBulkToBoundaryPropagator (hz : 0 < z) :
    HasDerivAt (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x))
      (normalizedScalarBulkToBoundaryPropagator Δ y (z, x) *
        (Δ ^ 2 * (z⁻¹ - 2 * z / (z ^ 2 + ‖x - y‖ ^ 2)) ^ 2 +
          Δ * (-(z ^ 2)⁻¹ - 2 / (z ^ 2 + ‖x - y‖ ^ 2) +
            4 * z ^ 2 / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2))) z := by
  have h : deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) =ᶠ[𝓝 z] fun s =>
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) *
        (Δ * scalarBulkToBoundaryPropagator Δ y (s, x) *
          (s⁻¹ - 2 * s / (s ^ 2 + ‖x - y‖ ^ 2))) := by
    filter_upwards [eventually_gt_nhds hz] with s hs
    rw [(hasDerivAt_normalizedScalarBulkToBoundaryPropagator hs).deriv,
      normalizedScalarBulkToBoundaryPropagator_eq]
    ring
  refine (((hasDerivAt_deriv_scalarBulkToBoundaryPropagator hz).const_mul
    _).congr_of_eventuallyEq h).congr_deriv ?_
  rw [normalizedScalarBulkToBoundaryPropagator_eq]
  ring

/-- The second radial derivative of the normalised bulk-to-boundary propagator is at most, in
absolute value, the propagator times a constant fixed by the scaling dimension over the square of
the radial coordinate, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma abs_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_le (hΔ : d / 2 < Δ) (hz : 0 < z) :
    |deriv (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z| ≤
      (Δ ^ 2 + 3 * Δ) / z ^ 2 * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hK := (normalizedScalarBulkToBoundaryPropagator_pos (y := y) (x := x) hΔ hz).le
  have ht : 0 < (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ := by positivity
  have ht' : z * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ ≤ z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith [sq_nonneg ‖x - y‖]
  have hzt := mul_pos hz ht
  have hw : (z⁻¹ - 2 * z / (z ^ 2 + ‖x - y‖ ^ 2)) ^ 2 ≤ z⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, mul_assoc]
    exact sq_le_sq' (by linarith) (by linarith)
  have hE : |-(z ^ 2)⁻¹ - 2 / (z ^ 2 + ‖x - y‖ ^ 2) + 4 * z ^ 2 / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2| ≤
      3 * z⁻¹ ^ 2 := by
    have hq : (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ ≤ z⁻¹ ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    have e : -(z ^ 2)⁻¹ - 2 / (z ^ 2 + ‖x - y‖ ^ 2) + 4 * z ^ 2 / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2 =
        -z⁻¹ ^ 2 - 2 * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹ + 4 * (z * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, inv_pow]
      ring
    rw [e, abs_le]
    constructor <;> nlinarith [mul_self_le_mul_self hzt.le ht',
      sq_nonneg (z * (z ^ 2 + ‖x - y‖ ^ 2)⁻¹)]
  rw [(hasDerivAt_deriv_normalizedScalarBulkToBoundaryPropagator hz).deriv, abs_mul,
    abs_of_nonneg hK, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hK
  rw [abs_mul, abs_mul, abs_of_nonneg hΔ₀, abs_of_nonneg (sq_nonneg Δ), abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hw (sq_nonneg Δ))
    (mul_le_mul_of_nonneg_left hE hΔ₀)).trans_eq ?_
  ring

@[fun_prop]
lemma measurable_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_left (Δ : ℝ) (x : Space d)
    (hz : 0 < z) : Measurable fun y =>
      deriv (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z := by
  simp only [(hasDerivAt_deriv_normalizedScalarBulkToBoundaryPropagator hz).deriv]
  fun_prop

/-- The second radial derivative of the normalised bulk-to-boundary propagator times a function of
the boundary point is integrable over the boundary point when the propagator times that function
is. -/
lemma integrable_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hz : 0 < z)
    (hf : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y) :
    Integrable fun y =>
      deriv (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z * f y := by
  refine (hf.norm.const_mul ((Δ ^ 2 + 3 * Δ) / z ^ 2)).mono'
    ((measurable_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_left Δ x
      hz).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
        (p := (z, x)) hz hf)) (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_eq_abs,
    norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le]
  exact mul_le_mul_of_nonneg_right
    (abs_deriv_deriv_normalizedScalarBulkToBoundaryPropagator_le hΔ hz) (norm_nonneg _)

/-- The normalised bulk-to-boundary propagator at positive radial coordinate is differentiable
along the boundary, with gradient proportional to the separation of the bulk point's boundary
position from the boundary point. -/
lemma hasFDerivAt_normalizedScalarBulkToBoundaryPropagator (hz : 0 < z) :
    HasFDerivAt (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v))
      ((-2 * Δ * (normalizedScalarBulkToBoundaryPropagator Δ y (z, x) / (z ^ 2 + ‖x - y‖ ^ 2))) •
        innerSL ℝ (x - y)) x := by
  refine ((hasFDerivAt_scalarBulkToBoundaryPropagator hz).const_mul
    (Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)))).congr_fderiv ?_
  rw [normalizedScalarBulkToBoundaryPropagator_eq, smul_smul]
  congr 1
  ring

/-- The derivative of the normalised bulk-to-boundary propagator along the boundary is at most, in
norm, the propagator times the scaling dimension over the radial coordinate, when the scaling
dimension exceeds half the dimension of the boundary. -/
lemma norm_fderiv_normalizedScalarBulkToBoundaryPropagator_le (hΔ : d / 2 < Δ) (hz : 0 < z) :
    ‖fderiv ℝ (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x‖ ≤
      Δ / z * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hK := (normalizedScalarBulkToBoundaryPropagator_pos (y := y) (x := x) hΔ hz).le
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have h : 2 * ‖x - y‖ / (z ^ 2 + ‖x - y‖ ^ 2) ≤ z⁻¹ := by
    rw [div_le_iff₀ hD, inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith [sq_nonneg (z - ‖x - y‖)]
  rw [(hasFDerivAt_normalizedScalarBulkToBoundaryPropagator hz).fderiv, norm_smul,
    innerSL_apply_norm, norm_mul, norm_mul, norm_div, norm_neg, Real.norm_ofNat,
    norm_of_nonneg hΔ₀, norm_of_nonneg hK, norm_of_nonneg hD.le]
  calc 2 * Δ * (normalizedScalarBulkToBoundaryPropagator Δ y (z, x) / (z ^ 2 + ‖x - y‖ ^ 2)) *
      ‖x - y‖ = Δ * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) *
        (2 * ‖x - y‖ / (z ^ 2 + ‖x - y‖ ^ 2)) := by ring
    _ ≤ Δ * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * z⁻¹ :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hΔ₀ hK)
    _ = _ := by ring

/-- The derivative of the normalised bulk-to-boundary propagator along the boundary, at positive
radial coordinate, is continuous in the boundary point. -/
lemma continuous_fderiv_normalizedScalarBulkToBoundaryPropagator_left (Δ : ℝ) (x : Space d)
    (hz : 0 < z) : Continuous fun y =>
      fderiv ℝ (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x := by
  have hD (y : Space d) : z ^ 2 + ‖x - y‖ ^ 2 ≠ 0 := by positivity
  simp only [(hasFDerivAt_normalizedScalarBulkToBoundaryPropagator hz).fderiv]
  exact (continuous_const.mul ((continuous_normalizedScalarBulkToBoundaryPropagator_left Δ
    (p := (z, x)) hz).div (by fun_prop) hD)).smul
    ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))

/-- The derivative of the normalised bulk-to-boundary propagator along the boundary times a
function of the boundary point is integrable over the boundary point when the propagator times
that function is. -/
lemma integrable_smul_fderiv_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hz : 0 < z)
    (hf : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y) :
    Integrable fun y =>
      f y • fderiv ℝ (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x := by
  refine (hf.norm.const_mul (Δ / z)).mono'
    ((aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
      (p := (z, x)) hz hf).smul (continuous_fderiv_normalizedScalarBulkToBoundaryPropagator_left Δ x
        hz).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_smul, norm_mul, ← mul_assoc, mul_comm,
    norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_normalizedScalarBulkToBoundaryPropagator_le hΔ hz)
    (norm_nonneg _)

/-- The derivative along the boundary of the normalised bulk-to-boundary propagator in a fixed
boundary direction `w` is itself differentiable along the boundary, at positive radial
coordinate. -/
lemma hasFDerivAt_fderiv_normalizedScalarBulkToBoundaryPropagator_apply (hz : 0 < z)
    (w : Space d) :
    HasFDerivAt
      (fun v => fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w)
      (normalizedScalarBulkToBoundaryPropagator Δ y (z, x) •
        ((4 * Δ * (Δ + 1) * inner ℝ (x - y) w / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2) • innerSL ℝ (x - y) -
          (2 * Δ / (z ^ 2 + ‖x - y‖ ^ 2)) • innerSL ℝ w)) x := by
  have hf : (fun v => fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w) =
      fun v => Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) *
        fderiv ℝ (fun u => scalarBulkToBoundaryPropagator Δ y (z, u)) v w := by
    funext v
    rw [(hasFDerivAt_normalizedScalarBulkToBoundaryPropagator hz).fderiv,
      (hasFDerivAt_scalarBulkToBoundaryPropagator hz).fderiv, smul_apply, smul_apply,
      normalizedScalarBulkToBoundaryPropagator_eq, smul_eq_mul, smul_eq_mul]
    ring
  rw [hf]
  refine ((hasFDerivAt_fderiv_scalarBulkToBoundaryPropagator_apply hz w).const_mul
    _).congr_fderiv ?_
  rw [normalizedScalarBulkToBoundaryPropagator_eq, smul_smul]

/-- The second derivative of the normalised bulk-to-boundary propagator along the boundary in the
boundary direction `w` is bounded in norm by the propagator times the length of `w` times a
constant fixed by the scaling dimension over the square of the radial coordinate. -/
lemma norm_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_le (hΔ : d / 2 < Δ)
    (hz : 0 < z) (w : Space d) :
    ‖fderiv ℝ (fun v =>
        fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w) x‖ ≤
      (4 * Δ ^ 2 + 6 * Δ) / z ^ 2 * ‖w‖ * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hΔ₀ : 0 ≤ Δ := le_trans (by positivity) hΔ.le
  have hK := (normalizedScalarBulkToBoundaryPropagator_pos (y := y) (x := x) hΔ hz).le
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have hz2 : 0 < z ^ 2 := pow_pos hz 2
  have h₁ : |4 * Δ * (Δ + 1) * inner ℝ (x - y) w / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2| * ‖x - y‖ ≤
      4 * Δ * (Δ + 1) / z ^ 2 * ‖w‖ := by
    have hc : 0 ≤ 4 * Δ * (Δ + 1) := by positivity
    rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos (pow_pos hD 2), div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hD 2) hz2]
    calc 4 * Δ * (Δ + 1) * |inner ℝ (x - y) w| * ‖x - y‖ * z ^ 2
        ≤ 4 * Δ * (Δ + 1) * (‖x - y‖ * ‖w‖) * ‖x - y‖ * z ^ 2 := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = 4 * Δ * (Δ + 1) * ‖w‖ * (z ^ 2 * ‖x - y‖ ^ 2) := by ring
      _ ≤ 4 * Δ * (Δ + 1) * ‖w‖ * (z ^ 2 + ‖x - y‖ ^ 2) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (z ^ 2), sq_nonneg (‖x - y‖ ^ 2)]
  have h₂ : |2 * Δ / (z ^ 2 + ‖x - y‖ ^ 2)| * ‖w‖ ≤ 2 * Δ / z ^ 2 * ‖w‖ := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [(hasFDerivAt_fderiv_normalizedScalarBulkToBoundaryPropagator_apply hz w).fderiv, norm_smul,
    norm_of_nonneg hK, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) hK
  rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm, Real.norm_eq_abs,
    Real.norm_eq_abs]
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

/-- The second derivative of the normalised bulk-to-boundary propagator along the boundary in a
fixed boundary direction is continuous in the boundary point. -/
lemma continuous_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_left (Δ : ℝ)
    (x w : Space d) (hz : 0 < z) : Continuous fun y => fderiv ℝ (fun v =>
      fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w) x := by
  have hD (y : Space d) : z ^ 2 + ‖x - y‖ ^ 2 ≠ 0 := by positivity
  have hi : Continuous fun y : Space d => innerSL ℝ (x - y) :=
    (innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)
  simp only [(hasFDerivAt_fderiv_normalizedScalarBulkToBoundaryPropagator_apply hz w).fderiv]
  exact (continuous_normalizedScalarBulkToBoundaryPropagator_left Δ (p := (z, x)) hz).smul
    (((Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero 2 (hD y)).smul hi).sub
      ((continuous_const.div (by fun_prop) hD).smul continuous_const))

/-- The second derivative of the normalised bulk-to-boundary propagator along the boundary in a
fixed boundary direction, times a function of the boundary point, is integrable over the boundary
point when the propagator times that function is. -/
lemma integrable_smul_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply
    (hΔ : d / 2 < Δ) {f : Space d → ℝ} (hz : 0 < z)
    (hf : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y)
    (w : Space d) :
    Integrable fun y => f y • fderiv ℝ (fun v =>
      fderiv ℝ (fun u => normalizedScalarBulkToBoundaryPropagator Δ y (z, u)) v w) x := by
  refine (hf.norm.const_mul ((4 * Δ ^ 2 + 6 * Δ) / z ^ 2 * ‖w‖)).mono'
    ((aestronglyMeasurable_of_integrable_normalizedScalarBulkToBoundaryPropagator_mul hΔ
      (p := (z, x)) hz hf).smul
      (continuous_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_left Δ x w
        hz).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_smul, norm_mul, ← mul_assoc, mul_comm,
    norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le]
  exact mul_le_mul_of_nonneg_right
    (norm_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply_le hΔ hz w) (norm_nonneg _)

/-- The flat Laplacian along the boundary of the normalised bulk-to-boundary propagator times a
function of the boundary point is integrable over the boundary point when the propagator times
that function is. -/
lemma integrable_laplacian_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hz : 0 < z)
    (hf : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y) :
    Integrable fun y =>
      Space.laplacian (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x * f y := by
  simp only [Space.laplacian_eq_sum_snd_deriv, Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  refine ((integrable_smul_fderiv_fderiv_normalizedScalarBulkToBoundaryPropagator_apply hΔ hz hf
    (Space.basis i)).apply_continuousLinearMap (Space.basis i)).congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_apply, smul_eq_mul, mul_comm, Space.deriv_eq, Space.deriv_eq_fderiv_fun]

/-!

## E. The Klein–Gordon equation

-/

variable (A : EuclideanAdS d)

/-- The anti-de Sitter Laplacian of the normalised bulk-to-boundary propagator at positive radial
coordinate, in terms of its two radial derivatives and its flat Laplacian along the boundary. -/
lemma laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_eq (hz : 0 < z) :
    A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) (z, x) =
      (z ^ 2 * (deriv (deriv fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z +
          Space.laplacian (fun v => normalizedScalarBulkToBoundaryPropagator Δ y (z, v)) x) +
        (1 - d) * z * deriv (fun s => normalizedScalarBulkToBoundaryPropagator Δ y (s, x)) z) /
        A.radius ^ 2 :=
  A.laplaceBeltrami_eq hz.ne'
    (by filter_upwards [eventually_gt_nhds hz] with s hs
        exact (hasDerivAt_normalizedScalarBulkToBoundaryPropagator hs).differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_normalizedScalarBulkToBoundaryPropagator hz).differentiableAt.hasDerivAt

/-- The normalised bulk-to-boundary propagator is an eigenfunction of the anti-de Sitter Laplacian
with eigenvalue `Δ (Δ − d) / radius²`, where `Δ` is the scaling dimension, `d` is the dimension of
the boundary and `radius` is the anti-de Sitter radius. -/
lemma laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator {p : ℝ × Space d}
    (hz : 0 < p.1) :
    A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) p =
      Δ * (Δ - d) / A.radius ^ 2 * normalizedScalarBulkToBoundaryPropagator Δ y p := by
  have h : normalizedScalarBulkToBoundaryPropagator Δ y = fun q =>
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y q :=
    funext (normalizedScalarBulkToBoundaryPropagator_eq Δ y)
  rw [h, A.laplaceBeltrami_const_mul, A.laplaceBeltrami_scalarBulkToBoundaryPropagator hz,
    mul_left_comm]

/-- The normalised bulk-to-boundary propagator solves the Klein–Gordon equation in anti-de Sitter
space when the squared mass times the squared anti-de Sitter radius equals `Δ (Δ − d)`, where `Δ`
is the scaling dimension and `d` is the dimension of the boundary. -/
lemma laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_sub_mul_eq_zero {massSq : ℝ}
    {p : ℝ × Space d} (hm : massSq * A.radius ^ 2 = Δ * (Δ - d)) (hz : 0 < p.1) :
    A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) p -
      massSq * normalizedScalarBulkToBoundaryPropagator Δ y p = 0 := by
  rw [A.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator hz, ← hm,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 A.radius_ne_zero), sub_self]

end EuclideanAdS
