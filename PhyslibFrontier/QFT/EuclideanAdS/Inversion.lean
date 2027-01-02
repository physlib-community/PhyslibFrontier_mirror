/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.Transvection.Basic
/-!

# The inversion of Euclidean anti-de Sitter space

## i. Overview

Euclidean anti-de Sitter space of dimension `d + 1` is covered by a radial coordinate `z > 0`
and a boundary position `x` in `d`-dimensional Euclidean space. The inversion divides the point
`(z, x)` by `z² + ‖x‖²`. On the conformal boundary, at `z = 0`, it is the usual inversion in the
unit sphere.

The inversion is an involution that maps the bulk `z > 0` onto itself. Its Jacobian determinant
at a bulk point is `-(z² + ‖x‖²)^(-(d+1))`, which is what makes it preserve the volume of
anti-de Sitter space.

## ii. Key results

- `EuclideanAdS.inversion` : the inversion of a bulk point.
- `EuclideanAdS.inversion_zero_mk` : the action of the inversion on the boundary.
- `EuclideanAdS.inversion_inversion` : the inversion is an involution.
- `EuclideanAdS.inversion_fst_pos_iff` : the inversion maps the bulk onto itself.
- `EuclideanAdS.det_fderiv_inversion` : the Jacobian determinant of the inversion.

## iii. Table of contents

- A. The inversion
- B. The inversion is an involution of the bulk
- C. The Jacobian of the inversion

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (4), the inversion, and (5), its Jacobian.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>. [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace EuclideanAdS

variable {d : ℕ} {p : ℝ × Space d}

/-!

## A. The inversion

-/

/-- The inversion of Euclidean anti-de Sitter space in the unit hemisphere centred at the origin of
the boundary, which divides a bulk point by `z² + ‖x‖²`. The first component of a point is its
radial coordinate `z` and the second is its boundary position `x`. -/
def inversion (p : ℝ × Space d) : ℝ × Space d :=
  (p.1 / (p.1 ^ 2 + ‖p.2‖ ^ 2), (p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹ • p.2)

lemma inversion_apply (z : ℝ) (x : Space d) :
    inversion (z, x) = (z / (z ^ 2 + ‖x‖ ^ 2), (z ^ 2 + ‖x‖ ^ 2)⁻¹ • x) := rfl

lemma inversion_fst (p : ℝ × Space d) : (inversion p).1 = p.1 / (p.1 ^ 2 + ‖p.2‖ ^ 2) := rfl

lemma inversion_snd (p : ℝ × Space d) : (inversion p).2 = (p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹ • p.2 := rfl

lemma inversion_eq_smul (p : ℝ × Space d) : inversion p = (p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹ • p :=
  Prod.ext (div_eq_inv_mul _ _) rfl

/-- On the conformal boundary the inversion of anti-de Sitter space is the inversion in the unit
sphere. -/
lemma inversion_zero_mk (y : Space d) :
    inversion (0, y) = (0, EuclideanGeometry.inversion 0 1 y) := by
  obtain ⟨v, rfl⟩ := Space.eq_vadd_zero y
  simp [inversion_apply, EuclideanGeometry.inversion_eq_lineMap, AffineMap.lineMap_apply,
    dist_zero_right]

/-!

## B. The inversion is an involution of the bulk

-/

/-- The inversion of anti-de Sitter space inverts the squared Euclidean distance of a point from
the origin of the boundary. -/
lemma inversion_fst_sq_add_norm_snd_sq (p : ℝ × Space d) :
    (inversion p).1 ^ 2 + ‖(inversion p).2‖ ^ 2 = (p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹ := by
  rw [inversion_fst, inversion_snd, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne (p.1 ^ 2 + ‖p.2‖ ^ 2) 0 with h | h
  · simp [h]
  · field_simp

/-- Applying the inversion of anti-de Sitter space twice returns the original point. -/
@[simp]
lemma inversion_inversion (p : ℝ × Space d) : inversion (inversion p) = p := by
  rw [inversion_eq_smul (inversion p), inversion_fst_sq_add_norm_snd_sq, inv_inv, inversion_eq_smul,
    smul_smul]
  rcases eq_or_ne (p.1 ^ 2 + ‖p.2‖ ^ 2) 0 with h | h
  · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    rw [h, zero_mul, zero_smul]
    exact (Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1)
      (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))).symm
  · rw [mul_inv_cancel₀ h, one_smul]

/-- The inversion of anti-de Sitter space is an involution. -/
lemma inversion_involutive : Function.Involutive (inversion (d := d)) := inversion_inversion

/-- The inversion of anti-de Sitter space sends a point into the bulk, where the radial coordinate
is positive, exactly when the point lies in the bulk. -/
@[simp]
lemma inversion_fst_pos_iff : 0 < (inversion p).1 ↔ 0 < p.1 := by
  have h (p : ℝ × Space d) (hp : 0 < p.1) : 0 < (inversion p).1 := by
    rw [inversion_fst]
    positivity
  exact ⟨fun hp => inversion_inversion p ▸ h _ hp, h p⟩

lemma measurable_inversion : Measurable (inversion (d := d)) := by
  rw [funext inversion_eq_smul]
  fun_prop

lemma measurableEmbedding_inversion : MeasurableEmbedding (inversion (d := d)) :=
  (⟨inversion_involutive.toPerm, measurable_inversion, measurable_inversion⟩ :
    ℝ × Space d ≃ᵐ ℝ × Space d).measurableEmbedding

/-!

## C. The Jacobian of the inversion

-/

/-- The derivative of the inversion of anti-de Sitter space at a bulk point `p = (z, x)` is the
reflection in the hyperplane orthogonal to `p`, divided by `z² + ‖x‖²`. -/
lemma hasFDerivAt_inversion (hz : 0 < p.1) :
    HasFDerivAt inversion ((p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹ • (ContinuousLinearMap.id ℝ (ℝ × Space d) -
      (2 / (p.1 ^ 2 + ‖p.2‖ ^ 2)) • (p.1 • ContinuousLinearMap.fst ℝ ℝ (Space d) +
        (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))).smulRight p)) p := by
  have hq : p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by positivity
  have hN : HasFDerivAt (fun p : ℝ × Space d => p.1 ^ 2 + ‖p.2‖ ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (Space d) +
        2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))) p := by
    simpa using (hasFDerivAt_fst.pow 2).fun_add hasFDerivAt_snd.norm_sq
  rw [funext inversion_eq_smul]
  refine (((hasDerivAt_inv hq).comp_hasFDerivAt p hN).fun_smul (hasFDerivAt_id p)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp only [Function.comp_apply, smul_add, neg_smul, id_eq, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, sub_apply]
  generalize p.1 ^ 2 + ‖p.2‖ ^ 2 = q
  module

lemma differentiableAt_inversion (hz : 0 < p.1) : DifferentiableAt ℝ inversion p :=
  (hasFDerivAt_inversion hz).differentiableAt

/-- The Jacobian determinant of the inversion of anti-de Sitter space at a bulk point `(z, x)` is
minus `(z² + ‖x‖²)⁻¹` to the power `d + 1`, the dimension of the space. -/
lemma det_fderiv_inversion (hz : 0 < p.1) :
    (fderiv ℝ inversion p).det = -((p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹) ^ (d + 1) := by
  have hq : p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by positivity
  have hT : ((ContinuousLinearMap.id ℝ (ℝ × Space d) -
      (2 / (p.1 ^ 2 + ‖p.2‖ ^ 2)) • (p.1 • ContinuousLinearMap.fst ℝ ℝ (Space d) +
        (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))).smulRight p :
      ℝ × Space d →L[ℝ] ℝ × Space d) : ℝ × Space d →ₗ[ℝ] ℝ × Space d) =
      LinearMap.transvection ((-(2 / (p.1 ^ 2 + ‖p.2‖ ^ 2))) •
        (p.1 • ContinuousLinearMap.fst ℝ ℝ (Space d) +
        (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))).toLinearMap) p := by
    refine LinearMap.ext fun v => ?_
    simp only [sub_eq_add_neg, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.coe_id,
      ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_fst,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_innerSL_apply,
      ContinuousLinearMap.coe_snd, LinearMap.add_apply, LinearMap.id_coe, id_eq,
      LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.coe_smulRight, LinearMap.fst_apply,
      smul_eq_mul, LinearMap.coe_comp, coe_innerₛₗ_apply, LinearMap.coe_snd, Function.comp_apply,
      LinearMap.transvection.apply]
    module
  rw [(hasFDerivAt_inversion hz).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hT, LinearMap.transvection.det,
    Module.finrank_prod, Module.finrank_self, Space.finrank_eq_dim, add_comm 1 d]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_fst, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_innerSL_apply, ContinuousLinearMap.coe_snd,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul,
    LinearMap.coe_comp, coe_innerₛₗ_apply, LinearMap.coe_snd, Function.comp_apply,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

end EuclideanAdS
