/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointCoefficient
/-!

# Convergence of the three-point Witten diagram with one operator at infinity

## i. Overview

The three-point Witten diagram of a cubic scalar interaction in Euclidean anti-de Sitter space of
dimension `d + 1`, with its third operator at the boundary point at infinity, is an integral over
the bulk vertex. Its integrand is the two bulk-to-boundary propagators of scaling dimensions `Δ 0`
and `Δ 1` times the radial coordinate to the power `Δ 2`. Only a convergent integral is a finite
three-point function of the boundary theory. Lean gives a divergent integral the value zero, which
has no physical meaning.

This file finds the scaling dimensions for which the integral converges. Take `Δ 0` and `Δ 1`
positive, the three scaling dimensions together more than `d`, and the two boundary points
distinct. Then the integral converges exactly when each scaling dimension is less than the sum of
the other two. When one of these three inequalities fails, the argument of a Gamma function in the
coefficient of the three-point function is zero or negative, and the integral diverges.

Whether the integral converges does not change under translations, rotations and dilations of the
boundary, so the question reduces to two boundary points at unit separation. The diagram is then
an integral over two Schwinger parameters, which is infinite when one of the inequalities fails.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagramAtInfinity_pos` : the diagram is positive where it
  converges.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow` : the diagram converges
  when each scaling dimension is less than the sum of the other two.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff` : the diagram
  converges exactly then.

## iii. Table of contents

- A. Positivity and convergence
- B. Convergence under translations, rotations and dilations
- C. The range of convergence

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (21) to (23), the diagram with one operator
  at infinity and its Gamma functions. The reference does not discuss where the integral
  converges.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {y₀ y₁ u : Space d}

/-!

## A. Positivity and convergence

-/

/-- The three-point Witten diagram with its third operator at infinity and the other two at
distinct boundary points, without its coupling and sign, is positive when each scaling dimension
is less than the sum of the other two and the three together exceed the dimension of the
boundary. -/
lemma threePointWittenDiagramAtInfinity_pos (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (hy : y₀ ≠ y₁) :
    0 < A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  rw [A.threePointWittenDiagramAtInfinity_eq_dist_rpow_mul_threePointCoefficient h₀ h₁ h₂ hd hy]
  exact mul_pos (rpow_pos_of_pos (dist_pos.mpr hy) _) (A.threePointCoefficient_pos h₀ h₁ h₂ hd)

/-- The integral over anti-de Sitter space in the three-point Witten diagram with its third
operator at infinity and the other two at distinct boundary points converges, when each scaling
dimension is less than the sum of the other two and the three together exceed the dimension of the
boundary. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow (h₀ : Δ 0 < Δ 1 + Δ 2)
    (h₁ : Δ 1 < Δ 2 + Δ 0) (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (hy : y₀ ≠ y₁) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure := by
  have h := (A.threePointWittenDiagramAtInfinity_pos h₀ h₁ h₂ hd hy).ne'
  rw [A.threePointWittenDiagramAtInfinity_eq] at h
  exact .of_integral_ne_zero h

/-!

## B. Convergence under translations, rotations and dilations

-/

/-- The three-point Witten diagram with its third operator at infinity converges at two translated
boundary points exactly when it converges at the original two points. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_add_iff (a : Space d) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) (y₀ + a) p *
      scalarBulkToBoundaryPropagator (Δ 1) (y₁ + a) p * p.1 ^ Δ 2) A.volumeMeasure ↔
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure := by
  refine ((A.measurePreserving_volumeMeasure_add a).integrable_comp_emb
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight a)).measurableEmbedding).symm.trans
    (integrable_congr (ae_of_all _ fun p => ?_))
  simp only [Function.comp_apply, scalarBulkToBoundaryPropagator_add]

/-- The three-point Witten diagram with its third operator at infinity converges at two rotated or
reflected boundary points exactly when it converges at the original two points. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_linearIsometryEquiv_iff
    (R : Space d ≃ₗᵢ[ℝ] Space d) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) (R y₀) p *
      scalarBulkToBoundaryPropagator (Δ 1) (R y₁) p * p.1 ^ Δ 2) A.volumeMeasure ↔
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure := by
  refine ((A.measurePreserving_volumeMeasure_linearIsometryEquiv R).integrable_comp_emb
    ((MeasurableEquiv.refl ℝ).prodCongr
      R.toHomeomorph.toMeasurableEquiv).measurableEmbedding).symm.trans
    (integrable_congr (ae_of_all _ fun p => ?_))
  simp only [Function.comp_apply, scalarBulkToBoundaryPropagator_linearIsometryEquiv]

/-- The three-point Witten diagram with its third operator at infinity converges at two rescaled
boundary points exactly when it converges at the original two points. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_smul_iff {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) (c • y₀) p *
      scalarBulkToBoundaryPropagator (Δ 1) (c • y₁) p * p.1 ^ Δ 2) A.volumeMeasure ↔
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure := by
  refine ((A.measurePreserving_volumeMeasure_smul hc).integrable_comp_emb
    (MeasurableEquiv.smul₀ c hc.ne').measurableEmbedding).symm.trans
    ((integrable_congr ?_).trans (integrable_const_mul_iff
      (IsUnit.mk0 _ (rpow_pos_of_pos hc (Δ 2 - Δ 0 - Δ 1)).ne') _))
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  rw [Function.comp_apply, scalarBulkToBoundaryPropagator_smul hc hp.le,
    scalarBulkToBoundaryPropagator_smul hc hp.le, Prod.smul_fst, smul_eq_mul,
    mul_rpow hc.le hp.le, sub_eq_add_neg, sub_eq_add_neg, rpow_add hc, rpow_add hc]
  ring

/-- The three-point Witten diagram with its third operator at infinity converges at two distinct
boundary points exactly when it converges at two boundary points at unit separation, one of them
the origin. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_norm_eq_one (hu : ‖u‖ = 1)
    (hy : y₀ ≠ y₁) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure ↔
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) u p *
      scalarBulkToBoundaryPropagator (Δ 1) 0 p * p.1 ^ Δ 2) A.volumeMeasure := by
  have hr : 0 < ‖y₀ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hn : ‖‖y₀ - y₁‖⁻¹ • (y₀ - y₁)‖ = ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne', hu]
  have ha := A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_add_iff (Δ := Δ)
    (y₀ := y₀ - y₁) (y₁ := 0) y₁
  have hs := A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_smul_iff (Δ := Δ)
    (y₀ := ‖y₀ - y₁‖⁻¹ • (y₀ - y₁)) (y₁ := 0) hr
  have hR := A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_linearIsometryEquiv_iff
    (Δ := Δ) (y₀ := ‖y₀ - y₁‖⁻¹ • (y₀ - y₁)) (y₁ := 0)
    (ℝ ∙ (‖y₀ - y₁‖⁻¹ • (y₀ - y₁) - u))ᗮ.reflection
  rw [sub_add_cancel, zero_add] at ha
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_zero] at hs
  rw [Submodule.reflection_sub hn, map_zero] at hR
  exact ha.trans (hs.trans hR.symm)

/-!

## C. The range of convergence

-/

/-- The three-point Witten diagram with its third operator at infinity and the other two at
distinct boundary points converges exactly when each scaling dimension is less than the sum of the
other two, provided the scaling dimensions of those two operators are positive and the three
together exceed the dimension of the boundary. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff (h₀ : 0 < Δ 0) (h₁ : 0 < Δ 1)
    (hd : d < Δ 0 + Δ 1 + Δ 2) (hy : y₀ ≠ y₁) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure ↔
      Δ 0 < Δ 1 + Δ 2 ∧ Δ 1 < Δ 2 + Δ 0 ∧ Δ 2 < Δ 0 + Δ 1 := by
  have : Nontrivial (Space d) := ⟨⟨y₀, y₁, hy⟩⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (Space d) zero_le_one
  refine ⟨fun h => ?_, fun h =>
    A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow h.1 h.2.1 h.2.2 hd hy⟩
  by_contra hΔ
  simp only [not_and_or, not_lt] at hΔ
  rw [A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_norm_eq_one hu hy] at h
  have hC : 0 < A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 * Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2) :=
    mul_pos (by have := A.radius_pos; positivity) (Gamma_pos_of_pos (by linarith))
  have hfin := (lintegral_ofReal_ne_top_iff_integrable
    (h.const_mul (Gamma (Δ 0) * Gamma (Δ 1))).aestronglyMeasurable
    (A.ae_volumeMeasure_pos.mono fun p hp => mul_nonneg
      (mul_pos (Gamma_pos_of_pos h₀) (Gamma_pos_of_pos h₁)).le (mul_nonneg (mul_nonneg
        (scalarBulkToBoundaryPropagator_pos (x := p.2) hp).le
        (scalarBulkToBoundaryPropagator_pos (x := p.2) hp).le) (rpow_nonneg hp.le _)))).mpr
    (h.const_mul (Gamma (Δ 0) * Gamma (Δ 1)))
  rw [A.lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand
      h₀ h₁ hd hu,
    setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun q _ =>
      ENNReal.ofReal_mul hC.le,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_threePointSchwingerIntegrand_eq_top hΔ,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne'] at hfin
  exact hfin rfl

end EuclideanAdS
