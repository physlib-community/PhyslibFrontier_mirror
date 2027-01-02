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
positive and the two boundary points distinct. Then the integral converges exactly when each
scaling dimension is less than the sum of the other two and the three together exceed `d`. When
one of these four inequalities fails, the argument of a Gamma function in the coefficient of the
three-point function is zero or negative, and the integral diverges.

Whether the integral converges does not change under translations, rotations and dilations of the
boundary, so the question reduces to two boundary points at unit separation. The diagram is then
an integral over two Schwinger parameters, which is infinite when one of the first three
inequalities fails.

Two of the divergences are also seen directly in the bulk, for scaling dimensions of any sign.
When the three scaling dimensions together do not exceed `d`, the integrand falls off too slowly
towards the boundary. When `Δ 2` is not less than `Δ 0 + Δ 1`, it falls off too slowly at large
radial coordinate. The range of convergence for scaling dimensions of any sign follows from that
of the diagram with all three operators at finite points, and is proved with it.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagramAtInfinity_pos` : the diagram is positive where it
  converges.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow` : the diagram converges
  when each scaling dimension is less than the sum of the other two.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff` : the diagram
  converges exactly then, when the three scaling dimensions together exceed `d`.
- `EuclideanAdS.not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow` : the diagram
  diverges when the three scaling dimensions together do not exceed `d`.
- `EuclideanAdS.not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_of_add_le` : the
  diagram diverges when `Δ 2` is not less than `Δ 0 + Δ 1`.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_pos` : the range of
  convergence for positive `Δ 0` and `Δ 1`.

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

/-- The integral over anti-de Sitter space in the three-point Witten diagram with its third
operator at infinity and the other two at distinct boundary points diverges, when the three
scaling dimensions together do not exceed the dimension of the boundary. -/
lemma not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow (hd : Δ 0 + Δ 1 + Δ 2 ≤ d)
    (hy : y₀ ≠ y₁) :
    ¬ Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure := by
  intro h
  have hr : 0 < dist y₀ y₁ := dist_pos.mpr hy
  have hc₀ : dist (y₀ + (y₀ - y₁)) y₀ = dist y₀ y₁ := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
  have hc₁ : dist (y₀ + (y₀ - y₁)) y₁ = 2 * dist y₀ y₁ := by
    rw [dist_eq_norm, dist_eq_norm, ← add_sub_assoc, ← two_smul ℝ y₀, sub_sub, ← two_smul ℝ y₁,
      ← smul_sub, norm_smul, Real.norm_ofNat]
  have hK {p : ℝ × Space d}
      (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (y₀ + (y₀ - y₁)) (dist y₀ y₁ / 2)) (Δ' : ℝ)
      {y : Space d} (hy₁ : dist y₀ y₁ ≤ dist (y₀ + (y₀ - y₁)) y)
      (hy₂ : dist (y₀ + (y₀ - y₁)) y ≤ 2 * dist y₀ y₁) :
      p.1 ^ Δ' * min (((dist y₀ y₁ / 2) ^ 2) ^ (-Δ')) ((1 + (3 * dist y₀ y₁) ^ 2) ^ (-Δ')) ≤
        scalarBulkToBoundaryPropagator Δ' y p := by
    have hx := Metric.mem_ball.mp hp.2
    have h₁ := dist_triangle (y₀ + (y₀ - y₁)) p.2 y
    have h₂ := dist_triangle p.2 (y₀ + (y₀ - y₁)) y
    rw [dist_comm (y₀ + (y₀ - y₁)) p.2, dist_eq_norm p.2 y] at h₁
    rw [dist_eq_norm p.2 y] at h₂
    refine rpow_mul_min_le_scalarBulkToBoundaryPropagator (by positivity) hp.1.1 ?_ ?_
    · linarith [sq_nonneg p.1, pow_le_pow_left₀ (by positivity)
        (show dist y₀ y₁ / 2 ≤ ‖p.2 - y‖ by linarith) 2]
    · linarith [pow_le_one₀ hp.1.1.le hp.1.2.le (n := 2), pow_le_pow_left₀ (norm_nonneg _)
        (show ‖p.2 - y‖ ≤ 3 * dist y₀ y₁ by linarith) 2]
  have hM (Δ' : ℝ) : 0 <
      min (((dist y₀ y₁ / 2) ^ 2) ^ (-Δ')) ((1 + (3 * dist y₀ y₁) ^ 2) ^ (-Δ')) :=
    lt_min (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos (by positivity) _)
  refine h.lintegral_lt_top.ne (A.lintegral_volumeMeasure_eq_top_of_forall_mem_Ioo_prod
    (by fun_prop) Metric.isOpen_ball.measurableSet
    (Metric.measure_ball_pos volume (y₀ + (y₀ - y₁)) (half_pos hr)).ne'
    (mul_pos (hM (Δ 0)) (hM (Δ 1))) hd fun p hp => ENNReal.ofReal_le_ofReal ?_)
  have hz : 0 < p.1 := hp.1.1
  rw [rpow_add hz, rpow_add hz]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul
    (hK hp (Δ 0) hc₀.ge (by linarith)) (hK hp (Δ 1) (by linarith) hc₁.le)
    (mul_nonneg (rpow_nonneg hz.le _) (hM _).le)
    (scalarBulkToBoundaryPropagator_pos (x := p.2) hz).le) (rpow_nonneg hz.le _))
  ring

/-- The integral over anti-de Sitter space in the three-point Witten diagram with its third
operator at infinity diverges, when the scaling dimension of that operator is not less than the
sum of the other two. -/
lemma not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_of_add_le
    (hΔ : Δ 0 + Δ 1 ≤ Δ 2) :
    ¬ Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure := by
  intro h
  have hm (Δ' : ℝ) : 0 < min 1 ((5 : ℝ) ^ (-Δ')) :=
    lt_min one_pos (rpow_pos_of_pos (by norm_num) _)
  refine h.lintegral_lt_top.ne (A.lintegral_volumeMeasure_eq_top_of_forall_norm_lt (by fun_prop)
    (mul_pos (hm (Δ 0)) (hm (Δ 1))) (sub_nonneg.mpr hΔ) (M := max ‖y₀‖ ‖y₁‖ + 1)
    (by positivity) fun p hM hp => ENNReal.ofReal_le_ofReal ?_)
  have hz : 0 < p.1 := lt_of_le_of_lt (by positivity) hM
  have h₀ : ‖p.2 - y₀‖ ≤ 2 * p.1 :=
    (norm_sub_le _ _).trans (by linarith [le_max_left ‖y₀‖ ‖y₁‖])
  have h₁ : ‖p.2 - y₁‖ ≤ 2 * p.1 :=
    (norm_sub_le _ _).trans (by linarith [le_max_right ‖y₀‖ ‖y₁‖])
  rw [sub_eq_add_neg, rpow_add hz, neg_add, rpow_add hz]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul
    (rpow_neg_mul_min_le_scalarBulkToBoundaryPropagator hz h₀)
    (rpow_neg_mul_min_le_scalarBulkToBoundaryPropagator hz h₁)
    (mul_nonneg (rpow_nonneg hz.le _) (hm _).le)
    (scalarBulkToBoundaryPropagator_pos (x := p.2) hz).le) (rpow_nonneg hz.le _))
  ring

/-- The three-point Witten diagram with its third operator at infinity and the other two at
distinct boundary points, of positive scaling dimensions, converges exactly when each scaling
dimension is less than the sum of the other two and the three together exceed the dimension of
the boundary. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_pos (h₀ : 0 < Δ 0)
    (h₁ : 0 < Δ 1) (hy : y₀ ≠ y₁) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure ↔
      (Δ 0 < Δ 1 + Δ 2 ∧ Δ 1 < Δ 2 + Δ 0 ∧ Δ 2 < Δ 0 + Δ 1) ∧ d < Δ 0 + Δ 1 + Δ 2 := by
  rcases lt_or_ge (d : ℝ) (Δ 0 + Δ 1 + Δ 2) with hd | hd
  · rw [A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff h₀ h₁ hd hy,
      and_iff_left hd]
  · exact iff_of_false (A.not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow hd hy)
      fun h => hd.not_gt h.2

end EuclideanAdS
