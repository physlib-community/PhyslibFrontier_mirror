/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.Inversion
public import PhyslibFrontier.QFT.EuclideanAdS.LaplaceBeltrami
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
/-!

# The scalar bulk-to-boundary propagator

## i. Overview

In Euclidean anti-de Sitter space of dimension `d + 1`, a scalar field sourced at the boundary
point `y` is described by the bulk-to-boundary propagator
`K_Δ(z, x; y) = (z / (z² + ‖x − y‖²))^Δ`. Here `Δ` is the scaling dimension of the dual
boundary operator. We leave out the normalisation constant of the propagator.

The propagator solves the Klein–Gordon equation for the squared mass `massSq` fixed by
`massSq * radius² = Δ (Δ − d)`, where `radius` is the anti-de Sitter radius. It also transforms
covariantly under the conformal maps of the boundary, extended into the bulk. As the boundary
point goes to infinity the propagator, rescaled to stay finite, becomes the power `z ^ Δ` of the
radial coordinate.

For `Δ ≥ 0` the propagator at one bulk point is at most a constant times the propagator from the
same boundary point at another bulk point. The constant depends on the two bulk points only, so
integrals over the boundary point can be compared at different bulk points.

## ii. Key results

- `EuclideanAdS.scalarBulkToBoundaryPropagator` : the unnormalised propagator.
- `EuclideanAdS.laplaceBeltrami_scalarBulkToBoundaryPropagator_sub_mul_eq_zero` :
  its Klein–Gordon equation.
- `EuclideanAdS.scalarBulkToBoundaryPropagator_inversion` : its covariance under inversion.
- `EuclideanAdS.tendsto_norm_rpow_mul_scalarBulkToBoundaryPropagator_cobounded` : its limit as
  the boundary point goes to infinity.
- `EuclideanAdS.scalarBulkToBoundaryPropagator_le_rpow_mul` : its comparison at two bulk points,
  uniform in the boundary point.

## iii. Table of contents

- A. The propagator
- B. Conformal covariance
- C. The boundary point at infinity
- D. Bounds and continuity in the bulk point
- E. Derivatives
- F. The Klein–Gordon equation

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (4), the inversion, (11), the propagator,
  and (14), the propagator under inversion.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>. [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open Real InnerProductSpace
open scoped Topology

namespace EuclideanAdS

variable {d : ℕ}

/-!

## A. The propagator

-/

/-- The unnormalised bulk-to-boundary propagator of scaling dimension `Δ`, from the boundary
point `y` to a bulk point, in any boundary dimension `d`. The first component of the bulk point is
its radial coordinate and the second is its boundary position. -/
def scalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d)
    (p : ℝ × Space d) : ℝ :=
  (p.1 / (p.1 ^ 2 + ‖p.2 - y‖ ^ 2)) ^ Δ

variable {Δ z : ℝ} {x y : Space d}

lemma scalarBulkToBoundaryPropagator_eq (Δ : ℝ) (y : Space d) (z : ℝ)
    (x : Space d) :
    scalarBulkToBoundaryPropagator Δ y (z, x) = (z / (z ^ 2 + ‖x - y‖ ^ 2)) ^ Δ := rfl

lemma scalarBulkToBoundaryPropagator_pos (hz : 0 < z) :
    0 < scalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [scalarBulkToBoundaryPropagator_eq]
  positivity

@[fun_prop]
lemma measurable_scalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) :
    Measurable (scalarBulkToBoundaryPropagator Δ y) := by
  have h : scalarBulkToBoundaryPropagator Δ y =
      fun p => (p.1 / (p.1 ^ 2 + ‖p.2 - y‖ ^ 2)) ^ Δ :=
    funext fun p => scalarBulkToBoundaryPropagator_eq Δ y p.1 p.2
  rw [h]
  fun_prop

/-- The bulk-to-boundary propagator is unchanged when the boundary point and the boundary
position of the bulk point are exchanged. -/
lemma scalarBulkToBoundaryPropagator_comm (Δ : ℝ) (y : Space d) (z : ℝ) (x : Space d) :
    scalarBulkToBoundaryPropagator Δ y (z, x) = scalarBulkToBoundaryPropagator Δ x (z, y) := by
  rw [scalarBulkToBoundaryPropagator_eq, norm_sub_rev, scalarBulkToBoundaryPropagator_eq]

/-- When the coordinate distance of the bulk point from the boundary point lies between two
positive bounds, the bulk-to-boundary propagator is at least a constant, fixed by the bounds,
times the radial coordinate to the power of the scaling dimension `Δ`. -/
lemma rpow_mul_min_le_scalarBulkToBoundaryPropagator {a b : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hax : a ≤ z ^ 2 + ‖x - y‖ ^ 2) (hxb : z ^ 2 + ‖x - y‖ ^ 2 ≤ b) :
    z ^ Δ * min (a ^ (-Δ)) (b ^ (-Δ)) ≤ scalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hq : 0 < z ^ 2 + ‖x - y‖ ^ 2 := ha.trans_le hax
  rw [scalarBulkToBoundaryPropagator_eq, div_rpow hz.le hq.le, div_eq_mul_inv, ← rpow_neg hq.le]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hz.le _)
  rcases le_total Δ 0 with hΔ | hΔ
  · exact (min_le_left _ _).trans (rpow_le_rpow ha.le hax (neg_nonneg.mpr hΔ))
  · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos hq hxb (neg_nonpos.mpr hΔ))

/-!

## B. Conformal covariance

-/

/-- The bulk-to-boundary propagator is unchanged when the bulk and boundary points are
translated together. -/
lemma scalarBulkToBoundaryPropagator_add (a : Space d) :
    scalarBulkToBoundaryPropagator Δ (y + a) (z, x + a) =
      scalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [scalarBulkToBoundaryPropagator_eq, add_sub_add_right_eq_sub,
    scalarBulkToBoundaryPropagator_eq]

/-- The bulk-to-boundary propagator is unchanged when the bulk and boundary points are rotated
or reflected together. -/
lemma scalarBulkToBoundaryPropagator_linearIsometryEquiv
    (R : Space d ≃ₗᵢ[ℝ] Space d) :
    scalarBulkToBoundaryPropagator Δ (R y) (z, R x) =
      scalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [scalarBulkToBoundaryPropagator_eq, ← map_sub, R.norm_map,
    scalarBulkToBoundaryPropagator_eq]

/-- Under a common rescaling of the bulk and boundary points the bulk-to-boundary propagator has
weight minus the scaling dimension `Δ`. -/
lemma scalarBulkToBoundaryPropagator_smul {c : ℝ} {p : ℝ × Space d} (hc : 0 < c)
    (hz : 0 ≤ p.1) :
    scalarBulkToBoundaryPropagator Δ (c • y) (c • p) =
      c ^ (-Δ) * scalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  have h : c * z / ((c * z) ^ 2 + ‖c • x - c • y‖ ^ 2) =
      c⁻¹ * (z / (z ^ 2 + ‖x - y‖ ^ 2)) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, mul_pow, ← mul_add, sq c,
      mul_assoc c c, mul_div_mul_left _ _ hc.ne', inv_mul_eq_div, div_div, mul_comm c]
  rw [Prod.smul_mk, smul_eq_mul, scalarBulkToBoundaryPropagator_eq, h,
    mul_rpow (inv_nonneg.mpr hc.le) (by positivity),
    inv_rpow hc.le, ← rpow_neg hc.le, scalarBulkToBoundaryPropagator_eq]

/-- The bulk-to-boundary propagator at radial coordinate `z` is `z` to the power minus the scaling
dimension `Δ` times the propagator from the origin at unit radial coordinate, with the separation
on the boundary measured in units of `z`. -/
lemma scalarBulkToBoundaryPropagator_eq_rpow_neg_mul (hz : 0 < z) :
    scalarBulkToBoundaryPropagator Δ y (z, x) =
      z ^ (-Δ) * scalarBulkToBoundaryPropagator Δ 0 (1, z⁻¹ • (x - y)) := by
  have h := scalarBulkToBoundaryPropagator_smul (Δ := Δ) (y := (0 : Space d))
    (p := (1, z⁻¹ • (x - y))) hz zero_le_one
  rw [smul_zero, Prod.smul_mk, smul_eq_mul, mul_one, smul_inv_smul₀ hz.ne'] at h
  rw [← h, ← scalarBulkToBoundaryPropagator_add (y := 0) (x := x - y) y, sub_add_cancel, zero_add]

/-- At a bulk point whose boundary position is within twice its radial coordinate `z` of the
boundary point, the bulk-to-boundary propagator is at least a constant times `z` to the power
minus the scaling dimension `Δ`. -/
lemma rpow_neg_mul_min_le_scalarBulkToBoundaryPropagator (hz : 0 < z) (hx : ‖x - y‖ ≤ 2 * z) :
    z ^ (-Δ) * min 1 (5 ^ (-Δ)) ≤ scalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hn : ‖z⁻¹ • (x - y) - 0‖ ≤ 2 := by
    rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hz.le, inv_mul_le_iff₀ hz]
    linarith
  have hb := rpow_mul_min_le_scalarBulkToBoundaryPropagator (Δ := Δ) (y := (0 : Space d))
    (x := z⁻¹ • (x - y)) one_pos one_pos
    (by rw [one_pow]; exact le_add_of_nonneg_right (sq_nonneg _))
    (show (1 : ℝ) ^ 2 + ‖z⁻¹ • (x - y) - 0‖ ^ 2 ≤ 5 by
      nlinarith [norm_nonneg (z⁻¹ • (x - y) - 0)])
  rw [one_rpow, one_rpow, one_mul] at hb
  rw [scalarBulkToBoundaryPropagator_eq_rpow_neg_mul hz]
  exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hz.le _)

/-- Inverting the bulk point in anti-de Sitter space and the boundary point `y` in the unit sphere
multiplies the bulk-to-boundary propagator by the norm `‖y‖` to the power twice the scaling
dimension `Δ`. -/
lemma scalarBulkToBoundaryPropagator_inversion {p : ℝ × Space d} (hz : 0 < p.1)
    (hy : y ≠ 0) :
    scalarBulkToBoundaryPropagator Δ (EuclideanGeometry.inversion 0 1 y) (inversion p) =
      (‖y‖ ^ 2) ^ Δ * scalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  have hr : 0 < z ^ 2 + ‖x‖ ^ 2 := by positivity
  have hq : 0 < ‖y‖ ^ 2 := by positivity
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have h : (z / (z ^ 2 + ‖x‖ ^ 2)) ^ 2 +
      ‖(z ^ 2 + ‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ ^ 2 =
      (z ^ 2 + ‖x - y‖ ^ 2) / ((z ^ 2 + ‖x‖ ^ 2) * ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real x y, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    have hr' := hr.ne'
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    field_simp
    ring
  have h' : z / (z ^ 2 + ‖x‖ ^ 2) /
      ((z ^ 2 + ‖x - y‖ ^ 2) / ((z ^ 2 + ‖x‖ ^ 2) * ‖y‖ ^ 2)) =
      ‖y‖ ^ 2 * (z / (z ^ 2 + ‖x - y‖ ^ 2)) := by
    field_simp
  have hb : EuclideanGeometry.inversion 0 1 y = (‖y‖ ^ 2)⁻¹ • y := by
    simpa [inversion_apply] using (congrArg Prod.snd (inversion_zero_mk y)).symm
  rw [hb, inversion_apply, scalarBulkToBoundaryPropagator_eq, h, h', mul_rpow hq.le (by positivity),
    scalarBulkToBoundaryPropagator_eq]

/-- The bulk-to-boundary propagator from a boundary point to the inversion of a bulk point is, up
to a power of the distance of the boundary point from the origin, the propagator from the boundary
point inverted in the unit sphere to the bulk point. -/
lemma scalarBulkToBoundaryPropagator_apply_inversion {p : ℝ × Space d} (hz : 0 < p.1)
    (hy : y ≠ 0) :
    scalarBulkToBoundaryPropagator Δ y (inversion p) = (‖y‖ ^ 2) ^ (-Δ) *
      scalarBulkToBoundaryPropagator Δ (EuclideanGeometry.inversion 0 1 y) p := by
  have hn : ‖EuclideanGeometry.inversion 0 1 y‖ = ‖y‖⁻¹ := by
    simpa using EuclideanGeometry.dist_inversion_center 0 y 1
  have h := scalarBulkToBoundaryPropagator_inversion (Δ := Δ) hz
    ((EuclideanGeometry.inversion_eq_center one_ne_zero).not.mpr hy)
  rwa [EuclideanGeometry.inversion_inversion 0 one_ne_zero, hn, inv_pow,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h

/-- The bulk-to-boundary propagator from the origin of the boundary, evaluated at the inversion of
a bulk point, is the radial coordinate of that point to the power of the scaling dimension `Δ`. -/
lemma scalarBulkToBoundaryPropagator_zero_inversion {p : ℝ × Space d} (hz : 0 < p.1) :
    scalarBulkToBoundaryPropagator Δ 0 (inversion p) = p.1 ^ Δ := by
  have hq : p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by positivity
  rw [← Prod.mk.eta (p := inversion p), scalarBulkToBoundaryPropagator_eq, sub_zero,
    inversion_fst_sq_add_norm_snd_sq, inversion_fst, div_inv_eq_mul, div_mul_cancel₀ _ hq]

/-!

## C. The boundary point at infinity

-/

/-- The bulk-to-boundary propagator to a bulk point of positive radial coordinate is continuous in
the boundary point. -/
lemma continuous_scalarBulkToBoundaryPropagator_left (Δ : ℝ) {p : ℝ × Space d} (hz : 0 < p.1) :
    Continuous fun y => scalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  have hD (y : Space d) : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  simp only [scalarBulkToBoundaryPropagator_eq]
  exact (continuous_const.div (by fun_prop) fun y => (hD y).ne').rpow_const
    fun y => Or.inl (div_pos hz (hD y)).ne'

/-- As the boundary point `y` goes to infinity, the bulk-to-boundary propagator from `y` times the
norm `‖y‖` to the power twice the scaling dimension `Δ` tends to the radial coordinate of the bulk
point to the power `Δ`. -/
lemma tendsto_norm_rpow_mul_scalarBulkToBoundaryPropagator_cobounded (Δ : ℝ) {p : ℝ × Space d}
    (hz : 0 < p.1) :
    Filter.Tendsto (fun y : Space d => ‖y‖ ^ (2 * Δ) * scalarBulkToBoundaryPropagator Δ y p)
      (Bornology.cobounded (Space d)) (𝓝 (p.1 ^ Δ)) := by
  have hq : 0 < (inversion p).1 := inversion_fst_pos_iff.mpr hz
  have h0 : Filter.Tendsto (fun y : Space d => EuclideanGeometry.inversion 0 1 y)
      (Bornology.cobounded (Space d)) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := Space d))).congr
      fun y => ?_
    rw [EuclideanGeometry.dist_inversion_center, one_pow, dist_zero_right, one_div,
      Function.comp_apply]
  have hc := ((continuous_scalarBulkToBoundaryPropagator_left Δ hq).tendsto 0).comp h0
  rw [scalarBulkToBoundaryPropagator_zero_inversion hz] at hc
  refine hc.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := Space d)).eventually_gt_atTop 0] with y hy
  have h := scalarBulkToBoundaryPropagator_apply_inversion (Δ := Δ) hq (norm_pos_iff.mp hy)
  rw [inversion_inversion] at h
  rw [Function.comp_apply, h, ← rpow_natCast, ← rpow_mul hy.le, ← mul_assoc, ← rpow_add hy]
  simp

/-!

## D. Bounds and continuity in the bulk point

-/

/-- The bulk-to-boundary propagator of nonnegative scaling dimension `Δ` is at most the radial
coordinate of the bulk point to the power `-Δ`. -/
lemma scalarBulkToBoundaryPropagator_le_rpow_neg (hΔ : 0 ≤ Δ) (hz : 0 < z) :
    scalarBulkToBoundaryPropagator Δ y (z, x) ≤ z ^ (-Δ) := by
  have h : z / (z ^ 2 + ‖x - y‖ ^ 2) ≤ z⁻¹ := by
    refine (div_le_div_of_nonneg_left hz.le (pow_pos hz 2)
      (le_add_of_nonneg_right (sq_nonneg _))).trans_eq ?_
    field_simp
  rw [scalarBulkToBoundaryPropagator_eq, rpow_neg hz.le, ← inv_rpow hz.le]
  exact rpow_le_rpow (by positivity) h hΔ

/-- The bulk-to-boundary propagator of nonnegative scaling dimension at one bulk point is at most
a constant times the propagator from the same boundary point at another bulk point, and the
constant is the same for every boundary point. -/
lemma scalarBulkToBoundaryPropagator_le_rpow_mul {z' : ℝ} {x' : Space d} (hΔ : 0 ≤ Δ)
    (hz : 0 < z) (hz' : 0 < z') :
    scalarBulkToBoundaryPropagator Δ y (z', x') ≤
      (2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z')) ^ Δ *
        scalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hq : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have hq' : 0 < z' ^ 2 + ‖x' - y‖ ^ 2 := by positivity
  have htri : ‖x - y‖ ^ 2 ≤ 2 * ‖x - x'‖ ^ 2 + 2 * ‖x' - y‖ ^ 2 := by
    nlinarith [norm_sub_le_norm_sub_add_norm_sub x x' y, sq_nonneg (‖x - x'‖ - ‖x' - y‖),
      norm_nonneg (x - y)]
  have h : z' / (z' ^ 2 + ‖x' - y‖ ^ 2) ≤
      2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z') * (z / (z ^ 2 + ‖x - y‖ ^ 2)) := by
    have e : 2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z') * (z / (z ^ 2 + ‖x - y‖ ^ 2)) =
        2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z' * (z ^ 2 + ‖x - y‖ ^ 2)) := by
      field_simp
    rw [e, div_le_div_iff₀ hq' (mul_pos hz' hq)]
    nlinarith [mul_nonneg (sq_nonneg z') (sub_nonneg.mpr htri),
      mul_nonneg (sq_nonneg z) (sq_nonneg z'), mul_nonneg (sq_nonneg z) (sq_nonneg ‖x' - y‖),
      mul_nonneg (sq_nonneg ‖x - x'‖) (sq_nonneg ‖x' - y‖), sq_nonneg (z' ^ 2)]
  rw [scalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_eq,
    ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (by positivity) h hΔ

/-- The bulk-to-boundary propagator is continuous in the bulk point, at positive radial
coordinate. -/
lemma continuousAt_scalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) {p : ℝ × Space d}
    (hz : 0 < p.1) : ContinuousAt (scalarBulkToBoundaryPropagator Δ y) p := by
  have h : scalarBulkToBoundaryPropagator Δ y =
      fun p => (p.1 / (p.1 ^ 2 + ‖p.2 - y‖ ^ 2)) ^ Δ :=
    funext fun p => scalarBulkToBoundaryPropagator_eq Δ y p.1 p.2
  have hD : 0 < p.1 ^ 2 + ‖p.2 - y‖ ^ 2 := by positivity
  rw [h]
  exact (ContinuousAt.div (f := fun q : ℝ × Space d => q.1)
    (g := fun q : ℝ × Space d => q.1 ^ 2 + ‖q.2 - y‖ ^ 2) (by fun_prop) (by fun_prop)
    hD.ne').rpow_const (Or.inl (div_pos hz hD).ne')

/-!

## E. Derivatives

-/

/-- The radial derivative of the bulk-to-boundary propagator at positive radial coordinate. -/
lemma hasDerivAt_scalarBulkToBoundaryPropagator (hz : 0 < z) :
    HasDerivAt (fun s => scalarBulkToBoundaryPropagator Δ y (s, x))
      (Δ * scalarBulkToBoundaryPropagator Δ y (z, x) *
        (z⁻¹ - 2 * z / (z ^ 2 + ‖x - y‖ ^ 2))) z := by
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have hq : 0 < z / (z ^ 2 + ‖x - y‖ ^ 2) := div_pos hz hD
  refine (((hasDerivAt_id' z).fun_div ((hasDerivAt_pow 2 z).add_const _) hD.ne').rpow_const
    (p := Δ) (Or.inl hq.ne')).congr_deriv ?_
  rw [rpow_sub_one hq.ne', scalarBulkToBoundaryPropagator_eq]
  field_simp
  push_cast
  ring

/-- The second radial derivative of the bulk-to-boundary propagator at positive radial
coordinate. -/
lemma hasDerivAt_deriv_scalarBulkToBoundaryPropagator (hz : 0 < z) :
    HasDerivAt
      (fun s => Δ * scalarBulkToBoundaryPropagator Δ y (s, x) *
        (s⁻¹ - 2 * s / (s ^ 2 + ‖x - y‖ ^ 2)))
      (scalarBulkToBoundaryPropagator Δ y (z, x) *
        (Δ ^ 2 * (z⁻¹ - 2 * z / (z ^ 2 + ‖x - y‖ ^ 2)) ^ 2 +
          Δ * (-(z ^ 2)⁻¹ - 2 / (z ^ 2 + ‖x - y‖ ^ 2) +
            4 * z ^ 2 / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2))) z := by
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  refine (((hasDerivAt_scalarBulkToBoundaryPropagator hz).const_mul Δ).fun_mul
    ((hasDerivAt_inv hz.ne').fun_sub (((hasDerivAt_id' z).const_mul 2).fun_div
      ((hasDerivAt_pow 2 z).add_const _) hD.ne'))).congr_deriv ?_
  have hz' := hz.ne'
  have hD' := hD.ne'
  push_cast
  field_simp
  ring

/-- The derivative of the bulk-to-boundary propagator along the boundary directions at positive
radial coordinate. -/
lemma hasFDerivAt_scalarBulkToBoundaryPropagator (hz : 0 < z) :
    HasFDerivAt (fun v => scalarBulkToBoundaryPropagator Δ y (z, v))
      ((-2 * Δ * (scalarBulkToBoundaryPropagator Δ y (z, x) / (z ^ 2 + ‖x - y‖ ^ 2))) •
        innerSL ℝ (x - y)) x := by
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have hq : 0 < z / (z ^ 2 + ‖x - y‖ ^ 2) := div_pos hz hD
  have hN : HasFDerivAt (fun v => z ^ 2 + ‖v - y‖ ^ 2) (2 • (innerSL ℝ) (x - y)) x := by
    simpa using (((hasFDerivAt_id x).sub_const y).norm_sq).const_add (z ^ 2)
  refine (((hasDerivAt_const _ z).fun_div (hasDerivAt_id' _) hD.ne' |>.rpow_const
    (p := Δ) (Or.inl hq.ne')).comp_hasFDerivAt x hN).congr_fderiv ?_
  rw [two_nsmul, ← two_smul ℝ, smul_smul]
  congr 1
  rw [rpow_sub_one hq.ne', scalarBulkToBoundaryPropagator_eq]
  field_simp
  ring

/-- The derivative along the boundary of the bulk-to-boundary propagator in a fixed boundary
direction `w` is itself differentiable along the boundary, at positive radial coordinate. -/
lemma hasFDerivAt_fderiv_scalarBulkToBoundaryPropagator_apply (hz : 0 < z) (w : Space d) :
    HasFDerivAt (fun v => fderiv ℝ (fun u => scalarBulkToBoundaryPropagator Δ y (z, u)) v w)
      (scalarBulkToBoundaryPropagator Δ y (z, x) •
        ((4 * Δ * (Δ + 1) * inner ℝ (x - y) w / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2) • innerSL ℝ (x - y) -
          (2 * Δ / (z ^ 2 + ‖x - y‖ ^ 2)) • innerSL ℝ w)) x := by
  have hD : 0 < z ^ 2 + ‖x - y‖ ^ 2 := by positivity
  have hN : HasFDerivAt (fun v => z ^ 2 + ‖v - y‖ ^ 2) (2 • (innerSL ℝ) (x - y)) x := by
    simpa using (((hasFDerivAt_id x).sub_const y).norm_sq).const_add (z ^ 2)
  have hf : (fun v => fderiv ℝ (fun u => scalarBulkToBoundaryPropagator Δ y (z, u)) v w) =
      fun v => -2 * Δ * (scalarBulkToBoundaryPropagator Δ y (z, v) * (z ^ 2 + ‖v - y‖ ^ 2)⁻¹) *
        innerSL ℝ w (v - y) := by
    funext v
    rw [(hasFDerivAt_scalarBulkToBoundaryPropagator hz).fderiv, div_eq_mul_inv, smul_apply,
      innerSL_apply_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul]
  have h := (((hasFDerivAt_scalarBulkToBoundaryPropagator (Δ := Δ) (y := y) (x := x) hz).fun_mul
    ((hasDerivAt_inv hD.ne').comp_hasFDerivAt x hN)).const_mul (-2 * Δ)).fun_mul
    ((innerSL ℝ w).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y))
  simp only [Function.comp_def, id_eq] at h
  rw [hf]
  refine h.congr_fderiv ?_
  ext u
  have hu : inner ℝ w u = inner ℝ u w := real_inner_comm _ _
  have hxy : inner ℝ w (x - y) = inner ℝ (x - y) w := real_inner_comm _ _
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_id,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hu, hxy]
  generalize z ^ 2 + ‖x - y‖ ^ 2 = q
  ring

/-- The flat Laplacian of the bulk-to-boundary propagator along the boundary directions. -/
lemma laplacian_scalarBulkToBoundaryPropagator (hz : 0 < z) :
    Space.laplacian (fun v => scalarBulkToBoundaryPropagator Δ y (z, v)) x =
      scalarBulkToBoundaryPropagator Δ y (z, x) *
        (4 * Δ * (Δ + 1) * ‖x - y‖ ^ 2 / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2
          - 2 * d * Δ / (z ^ 2 + ‖x - y‖ ^ 2)) := by
  have hterm (i : Fin d) : Space.deriv i
      (Space.deriv i fun v => scalarBulkToBoundaryPropagator Δ y (z, v)) x =
      scalarBulkToBoundaryPropagator Δ y (z, x) *
        (4 * Δ * (Δ + 1) * inner ℝ (x - y) (Space.basis i) ^ 2 / (z ^ 2 + ‖x - y‖ ^ 2) ^ 2
          - 2 * Δ / (z ^ 2 + ‖x - y‖ ^ 2)) := by
    rw [Space.deriv_eq, Space.deriv_eq_fderiv_fun,
      (hasFDerivAt_fderiv_scalarBulkToBoundaryPropagator_apply hz (Space.basis i)).fderiv]
    simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      Space.basis.inner_eq_one i]
    ring
  rw [Space.laplacian_eq_sum_snd_deriv]
  dsimp only
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, Space.basis.sum_sq_inner_left, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-!

## F. The Klein–Gordon equation

-/

variable (A : EuclideanAdS d)

/-- The bulk-to-boundary propagator is an eigenfunction of the anti-de Sitter Laplacian with
eigenvalue `Δ (Δ − d) / radius²`, where `Δ` is the scaling dimension, `d` is the dimension of the
boundary and `radius` is the anti-de Sitter radius. -/
lemma laplaceBeltrami_scalarBulkToBoundaryPropagator {p : ℝ × Space d}
    (hz : 0 < p.1) :
    A.laplaceBeltrami (scalarBulkToBoundaryPropagator Δ y) p =
      Δ * (Δ - d) / A.radius ^ 2 * scalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  dsimp only at hz
  rw [A.laplaceBeltrami_eq hz.ne'
    (by filter_upwards [eventually_gt_nhds hz] with s hs
        exact hasDerivAt_scalarBulkToBoundaryPropagator hs)
    (hasDerivAt_deriv_scalarBulkToBoundaryPropagator hz),
    laplacian_scalarBulkToBoundaryPropagator hz, div_mul_eq_mul_div]
  congr 1
  have hD : z ^ 2 + ‖x - y‖ ^ 2 ≠ 0 := by positivity
  have hz' := hz.ne'
  field_simp
  ring

/-- The bulk-to-boundary propagator solves the Klein–Gordon equation in anti-de Sitter space
when the squared mass times the squared anti-de Sitter radius equals `Δ (Δ − d)`, where `Δ` is
the scaling dimension and `d` is the dimension of the boundary. -/
lemma laplaceBeltrami_scalarBulkToBoundaryPropagator_sub_mul_eq_zero {massSq : ℝ}
    {p : ℝ × Space d} (hm : massSq * A.radius ^ 2 = Δ * (Δ - d))
    (hz : 0 < p.1) :
    A.laplaceBeltrami (scalarBulkToBoundaryPropagator Δ y) p -
      massSq * scalarBulkToBoundaryPropagator Δ y p = 0 := by
  rw [A.laplaceBeltrami_scalarBulkToBoundaryPropagator hz, ← hm,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 A.radius_ne_zero), sub_self]

end EuclideanAdS
