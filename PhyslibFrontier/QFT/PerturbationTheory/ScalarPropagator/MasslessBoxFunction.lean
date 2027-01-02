/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.MasslessBoxSecondSymanzikPolynomial
/-!

# The massless box function of the two conformal cross-ratios

## i. Overview

The massless scalar box integral in four Euclidean dimensions is conformally covariant. Once
the product of the squared distances between its first and third and between its second and
fourth external points is divided out, it depends on the four external points only through
their two conformal cross-ratios `u` and `v`. The function of `u` and `v` that remains, with
a factor `π ^ 2` taken out, is the massless box function. It is an integral over three
Feynman parameters, obtained from the Feynman parameter representation of the box integral by
rescaling each Feynman parameter by a ratio of squared distances.

In the numbering of the external points `p 0`, `p 1`, `p 2`, `p 3` of the box integral, `u`
is the conformal cross-ratio of `p 0, p 1, p 2, p 3` and `v` is that of `p 0, p 3, p 2, p 1`.

The box integral does not depend on the order of its external points, but the cross-ratios
and the distances divided out do. Exchanging `p 1` and `p 2` replaces `u` and `v` by `u⁻¹`
and `v / u`. Exchanging `p 2` and `p 3` replaces them by `u / v` and `v⁻¹`. Exchanging `p 1`
and `p 3` exchanges `u` and `v`. The box function at the new cross-ratios is the box function
at `u` and `v` times `u`, `v` and one respectively. These relations hold for all positive `u`
and `v`, by a change of Feynman parameters.

The integral over the Feynman parameters makes sense for all positive `u` and `v`, not only
at the cross-ratios of four points of Euclidean space. Lowering `u` and `v` by a bounded
factor raises the integrand by a bounded factor. The convergence of the box integral with
four distinct external points therefore gives the convergence of the box function at all
positive `u` and `v`. There the box function is positive, does not increase when `u` and `v`
increase, and is continuous. The integral over the first Feynman parameter is elementary,
which leaves an integral over the other two.

## ii. Key results

- `FeynmanParametrisation.masslessBoxFunction` is the function of the two cross-ratios.
- `FeynmanParametrisation.masslessBoxIntegral_eq_masslessBoxFunction_div` writes the box
  integral through it.
- `FeynmanParametrisation.masslessBoxFunction_pos` says that it is positive at the
  cross-ratios of four distinct points.
- `FeynmanParametrisation.masslessBoxFunction_inv_div`,
  `FeynmanParametrisation.masslessBoxFunction_div_inv` and
  `FeynmanParametrisation.masslessBoxFunction_comm` relate its values at the cross-ratios of
  the external points taken in different orders.
- `FeynmanParametrisation.integrableOn_masslessBoxFunctionIntegrand` and
  `FeynmanParametrisation.masslessBoxFunction_pos_of_pos` are its convergence and positivity
  at all positive cross-ratios.
- `FeynmanParametrisation.masslessBoxFunction_le_of_le` and
  `FeynmanParametrisation.continuousOn_masslessBoxFunction` say that it does not increase
  with the cross-ratios and is continuous in them.
- `FeynmanParametrisation.masslessBoxFunction_eq_integral_Ioi_prod_Ioi` writes it as an
  integral over two Feynman parameters.

## iii. Table of contents

- A. The box function
- B. The box integral as a function of the cross-ratios
- C. Exchanging the external points
- D. Convergence for all positive cross-ratios
- E. Integrating out the first Feynman parameter

## iv. References

* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 4.1.1, equations
  (4.3) and (4.4), the cross diagram as a distance factor times a parametric integral that
  depends on the cross-ratios only. <https://ar5iv.labs.arxiv.org/html/2201.09626#S4.SS1>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]
* F. A. Dolan and H. Osborn, Conformal four point functions and the operator product
  expansion, section 2, the two conformal invariants `u` and `v` of four points.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0011040#S2>. [ref: dolan_osborn_2001]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped Topology

namespace FeynmanParametrisation

/-!

## A. The box function

-/

/-- The integrand of the massless box function of the two conformal cross-ratios `u` and `v`.
It is the inverse square of a polynomial in the three Feynman parameters, the components of
`t`, whose coefficients are one or a cross-ratio. Where the polynomial vanishes Lean returns
zero. -/
def masslessBoxFunctionIntegrand (u v : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  ((t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v * t.2.2 + u * t.2.1 * t.2.2) ^ 2)⁻¹

/-- The massless box function of the two conformal cross-ratios `u` and `v` of the four
external points of the massless scalar box integral in four Euclidean dimensions. It is an
integral over three positive Feynman parameters. If the integral diverges Lean returns
zero. -/
def masslessBoxFunction (u v : ℝ) : ℝ :=
  ∫ t in feynmanParameterOctant, masslessBoxFunctionIntegrand u v t

variable {u v : ℝ} {t : ℝ × ℝ × ℝ}

lemma masslessBoxFunctionIntegrand_eq (u v : ℝ) (t : ℝ × ℝ × ℝ) :
    masslessBoxFunctionIntegrand u v t =
      ((t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v * t.2.2 + u * t.2.1 * t.2.2) ^ 2)⁻¹ := rfl

lemma masslessBoxFunctionIntegrand_nonneg (u v : ℝ) (t : ℝ × ℝ × ℝ) :
    0 ≤ masslessBoxFunctionIntegrand u v t := by
  rw [masslessBoxFunctionIntegrand_eq]
  positivity

@[fun_prop]
lemma measurable_masslessBoxFunctionIntegrand (u v : ℝ) :
    Measurable (masslessBoxFunctionIntegrand u v) := by
  rw [funext (masslessBoxFunctionIntegrand_eq u v)]
  fun_prop

/-- For conformal cross-ratios that are not negative and positive Feynman parameters, the
integrand of the massless box function is positive. -/
lemma masslessBoxFunctionIntegrand_pos (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : t ∈ feynmanParameterOctant) : 0 < masslessBoxFunctionIntegrand u v t := by
  obtain ⟨h1, h2, h3⟩ := mem_feynmanParameterOctant.mp ht
  rw [masslessBoxFunctionIntegrand_eq]
  positivity

lemma masslessBoxFunction_eq (u v : ℝ) :
    masslessBoxFunction u v =
      ∫ t in feynmanParameterOctant, masslessBoxFunctionIntegrand u v t := rfl

/-- The massless box function of the two conformal cross-ratios is never negative. -/
lemma masslessBoxFunction_nonneg (u v : ℝ) : 0 ≤ masslessBoxFunction u v := by
  rw [masslessBoxFunction_eq]
  exact integral_nonneg (masslessBoxFunctionIntegrand_nonneg u v)

/-!

## B. The box integral as a function of the cross-ratios

-/

variable {p : Fin 4 → Space 4}

/-- The massless scalar box integral with distinct external points is `π ^ 2` times the
massless box function of the two conformal cross-ratios of the external points, divided by
the product of the squared distances between the first and third and between the second and
fourth external points. -/
lemma masslessBoxIntegral_eq_masslessBoxFunction_div (hp : Function.Injective p) :
    masslessBoxIntegral p =
      π ^ 2 * masslessBoxFunction (Space.conformalCrossRatio (p 0) (p 1) (p 2) (p 3))
        (Space.conformalCrossRatio (p 0) (p 3) (p 2) (p 1)) /
          (‖p 0 - p 2‖ ^ 2 * ‖p 1 - p 3‖ ^ 2) := by
  have h (i j : Fin 4) (hij : i ≠ j) : 0 < ‖p i - p j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hij))
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have key : ∫ t in feynmanParameterOctant, (masslessBoxSecondSymanzikPolynomial p
      (‖p 0 - p 2‖ ^ 2 / ‖p 1 - p 2‖ ^ 2 * t.1, ‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 2‖ ^ 2 * t.2.1,
        ‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 3‖ ^ 2 * t.2.2) ^ 2)⁻¹ =
      (‖p 0 - p 2‖ ^ 2 / ‖p 1 - p 2‖ ^ 2 * (‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 2‖ ^ 2) *
        (‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 3‖ ^ 2))⁻¹ *
        ∫ a in feynmanParameterOctant, (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹ :=
    integral_feynmanParameterOctant_comp_mul
      (fun a => (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹)
      (c := (‖p 0 - p 2‖ ^ 2 / ‖p 1 - p 2‖ ^ 2, ‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 2‖ ^ 2,
        ‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 3‖ ^ 2))
      (mem_feynmanParameterOctant.mpr ⟨by positivity, by positivity, by positivity⟩)
  simp only [masslessBoxSecondSymanzikPolynomial_div_mul hp, mul_pow _ (_ + _), mul_inv,
    ← masslessBoxFunctionIntegrand_eq] at key
  rw [integral_const_mul, ← masslessBoxFunction_eq] at key
  rw [masslessBoxIntegral_eq_integral_feynmanParameterOctant hp]
  generalize (∫ a in feynmanParameterOctant,
    (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹) = I at key ⊢
  field_simp at key ⊢
  exact key.symm

/-- The massless box function is positive at the two conformal cross-ratios of four distinct
points of four-dimensional Euclidean space. -/
lemma masslessBoxFunction_pos (hp : Function.Injective p) :
    0 < masslessBoxFunction (Space.conformalCrossRatio (p 0) (p 1) (p 2) (p 3))
      (Space.conformalCrossRatio (p 0) (p 3) (p 2) (p 1)) := by
  have h := masslessBoxIntegral_pos hp
  have hd : 0 < ‖p 0 - p 2‖ ^ 2 * ‖p 1 - p 3‖ ^ 2 := mul_pos
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne (by decide)))) 2)
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne (by decide)))) 2)
  rw [masslessBoxIntegral_eq_masslessBoxFunction_div hp, div_pos_iff_of_pos_right hd] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h

/-!

## C. Exchanging the external points

-/

/-- The massless box function at the conformal cross-ratios of the external points of the
massless box integral with the second and third exchanged is the first cross-ratio `u` times
its value at the original cross-ratios. -/
lemma masslessBoxFunction_inv_div (hu : 0 < u) (v : ℝ) :
    masslessBoxFunction u⁻¹ (v / u) = u * masslessBoxFunction u v := by
  let f : ℝ × ℝ × ℝ → ℝ := masslessBoxFunctionIntegrand u v
  calc masslessBoxFunction u⁻¹ (v / u)
    _ = ∫ t in feynmanParameterOctant, f (1 * t.2.1, 1 * t.1, u⁻¹ * t.2.2) := by
      rw [masslessBoxFunction_eq]
      refine setIntegral_congr_fun measurableSet_feynmanParameterOctant fun t _ => ?_
      simp only [f, masslessBoxFunctionIntegrand_eq]
      congr 2
      field_simp
      ring
    _ = ∫ t in feynmanParameterOctant, f (1 * t.1, 1 * t.2.1, u⁻¹ * t.2.2) :=
      integral_feynmanParameterOctant_comp_swap_left
        fun a => f (1 * a.1, 1 * a.2.1, u⁻¹ * a.2.2)
    _ = (1 * 1 * u⁻¹)⁻¹ * ∫ a in feynmanParameterOctant, f a :=
      integral_feynmanParameterOctant_comp_mul f (c := (1, 1, u⁻¹))
        (mem_feynmanParameterOctant.mpr ⟨one_pos, one_pos, inv_pos.mpr hu⟩)
    _ = u * masslessBoxFunction u v := by
      rw [one_mul, one_mul, inv_inv, masslessBoxFunction_eq]

/-- The massless box function at the conformal cross-ratios of the external points of the
massless box integral with the third and fourth exchanged is the second cross-ratio `v` times
its value at the original cross-ratios. -/
lemma masslessBoxFunction_div_inv (u : ℝ) (hv : 0 < v) :
    masslessBoxFunction (u / v) v⁻¹ = v * masslessBoxFunction u v := by
  let f : ℝ × ℝ × ℝ → ℝ := masslessBoxFunctionIntegrand u v
  calc masslessBoxFunction (u / v) v⁻¹
    _ = ∫ t in feynmanParameterOctant, v ^ 2 * f (v * t.1, 1 * t.2.2, 1 * t.2.1) := by
      rw [masslessBoxFunction_eq]
      refine setIntegral_congr_fun measurableSet_feynmanParameterOctant fun t _ => ?_
      simp only [f, masslessBoxFunctionIntegrand_eq]
      rw [show v * t.1 + 1 * t.2.2 + v * t.1 * (1 * t.2.2) + v * t.1 * (1 * t.2.1) +
          v * (1 * t.2.1) + u * (1 * t.2.2) * (1 * t.2.1) =
          v * (t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v⁻¹ * t.2.2 + u / v * t.2.1 * t.2.2) by
        field_simp
        ring, mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hv.ne')]
    _ = v ^ 2 * ∫ t in feynmanParameterOctant, f (v * t.1, 1 * t.2.2, 1 * t.2.1) :=
      integral_const_mul _ _
    _ = v ^ 2 * ∫ t in feynmanParameterOctant, f (v * t.1, 1 * t.2.1, 1 * t.2.2) := by
      rw [integral_feynmanParameterOctant_comp_swap_right
        fun a => f (v * a.1, 1 * a.2.1, 1 * a.2.2)]
    _ = v ^ 2 * ((v * 1 * 1)⁻¹ * ∫ a in feynmanParameterOctant, f a) := by
      rw [integral_feynmanParameterOctant_comp_mul f (c := (v, 1, 1))
        (mem_feynmanParameterOctant.mpr ⟨hv, one_pos, one_pos⟩)]
    _ = v * masslessBoxFunction u v := by
      rw [mul_one, mul_one, ← mul_assoc, pow_two, mul_inv_cancel_right₀ hv.ne',
        masslessBoxFunction_eq]

/-- The massless box function is symmetric under exchange of its two positive conformal
cross-ratios. -/
lemma masslessBoxFunction_comm (hu : 0 < u) (hv : 0 < v) :
    masslessBoxFunction u v = masslessBoxFunction v u := by
  have h := masslessBoxFunction_div_inv u⁻¹ (div_pos hv hu)
  rw [masslessBoxFunction_inv_div hu v, inv_div, show u⁻¹ / (v / u) = v⁻¹ by field_simp,
    masslessBoxFunction_inv_div hv u] at h
  field_simp at h
  exact h.symm

/-!

## D. Convergence for all positive cross-ratios

-/

variable {u₀ v₀ c : ℝ}

lemma masslessBoxFunctionIntegrand_le_mul (hc : 0 < c) (hc1 : c ≤ 1) (hu₀ : 0 ≤ u₀)
    (hv₀ : 0 ≤ v₀) (hu : c * u₀ ≤ u) (hv : c * v₀ ≤ v) (ht : t ∈ feynmanParameterOctant) :
    masslessBoxFunctionIntegrand u v t ≤ (c ^ 2)⁻¹ * masslessBoxFunctionIntegrand u₀ v₀ t := by
  obtain ⟨h1, h2, h3⟩ := mem_feynmanParameterOctant.mp ht
  have hle : c * (t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v₀ * t.2.2 + u₀ * t.2.1 * t.2.2) ≤
      t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v * t.2.2 + u * t.2.1 * t.2.2 := by
    have hc1' := sub_nonneg.mpr hc1
    linarith [mul_nonneg hc1' h1.le, mul_nonneg hc1' h2.le, mul_nonneg hc1' (mul_pos h1 h2).le,
      mul_nonneg hc1' (mul_pos h1 h3).le, mul_nonneg (sub_nonneg.mpr hv) h3.le,
      mul_nonneg (sub_nonneg.mpr hu) (mul_pos h2 h3).le]
  rw [masslessBoxFunctionIntegrand_eq, masslessBoxFunctionIntegrand_eq, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)

/-- The integral over positive Feynman parameters which defines the massless box function
converges for all positive conformal cross-ratios. -/
lemma integrableOn_masslessBoxFunctionIntegrand (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (masslessBoxFunctionIntegrand u v) feynmanParameterOctant := by
  have hp : Function.Injective fun i : Fin 4 => (Space.basis i : Space 4) :=
    Space.basis.toBasis.injective
  have hu₀ := Space.conformalCrossRatio_pos (hp.ne (by decide : (0 : Fin 4) ≠ 1))
    (hp.ne (by decide : (2 : Fin 4) ≠ 3)) (hp.ne (by decide : (0 : Fin 4) ≠ 2))
    (hp.ne (by decide : (1 : Fin 4) ≠ 3))
  have hv₀ := Space.conformalCrossRatio_pos (hp.ne (by decide : (0 : Fin 4) ≠ 3))
    (hp.ne (by decide : (2 : Fin 4) ≠ 1)) (hp.ne (by decide : (0 : Fin 4) ≠ 2))
    (hp.ne (by decide : (3 : Fin 4) ≠ 1))
  have h₀ := masslessBoxFunction_pos hp
  generalize Space.conformalCrossRatio (Space.basis (0 : Fin 4) : Space 4) (Space.basis 1)
    (Space.basis 2) (Space.basis 3) = u₀ at hu₀ h₀
  generalize Space.conformalCrossRatio (Space.basis (0 : Fin 4) : Space 4) (Space.basis 3)
    (Space.basis 2) (Space.basis 1) = v₀ at hv₀ h₀
  have hi : IntegrableOn (masslessBoxFunctionIntegrand u₀ v₀) feynmanParameterOctant := by
    by_contra h
    exact h₀.ne' (integral_undef h)
  have hc : 0 < min 1 (min (u / u₀) (v / v₀)) :=
    lt_min one_pos (lt_min (div_pos hu hu₀) (div_pos hv hv₀))
  refine Integrable.mono' (hi.const_mul ((min 1 (min (u / u₀) (v / v₀))) ^ 2)⁻¹)
    (measurable_masslessBoxFunctionIntegrand u v).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_feynmanParameterOctant] with t ht
  rw [Real.norm_of_nonneg (masslessBoxFunctionIntegrand_nonneg u v t)]
  exact masslessBoxFunctionIntegrand_le_mul hc (min_le_left _ _) hu₀.le hv₀.le
    ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hu₀.le).trans_eq
      (div_mul_cancel₀ u hu₀.ne'))
    ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hv₀.le).trans_eq
      (div_mul_cancel₀ v hv₀.ne')) ht

/-- The massless box function is positive for all positive conformal cross-ratios. -/
lemma masslessBoxFunction_pos_of_pos (hu : 0 < u) (hv : 0 < v) :
    0 < masslessBoxFunction u v := by
  rw [masslessBoxFunction_eq, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (masslessBoxFunctionIntegrand_nonneg u v))
    (integrableOn_masslessBoxFunctionIntegrand hu hv)]
  exact volume_feynmanParameterOctant_pos.trans_le (measure_mono fun t ht =>
    ⟨(masslessBoxFunctionIntegrand_pos hu.le hv.le ht).ne', ht⟩)

/-- The massless box function does not increase when its two positive conformal cross-ratios
increase. -/
lemma masslessBoxFunction_le_of_le {u' v' : ℝ} (hu : 0 < u) (hv : 0 < v) (huu' : u ≤ u')
    (hvv' : v ≤ v') : masslessBoxFunction u' v' ≤ masslessBoxFunction u v := by
  refine setIntegral_mono_on
    (integrableOn_masslessBoxFunctionIntegrand (hu.trans_le huu') (hv.trans_le hvv'))
    (integrableOn_masslessBoxFunctionIntegrand hu hv) measurableSet_feynmanParameterOctant
    fun t ht => ?_
  have h := masslessBoxFunctionIntegrand_le_mul one_pos le_rfl hu.le hv.le
    ((one_mul u).trans_le huu') ((one_mul v).trans_le hvv') ht
  rwa [one_pow, inv_one, one_mul] at h

/-- The massless box function is continuous in its two conformal cross-ratios where both are
positive. -/
lemma continuousOn_masslessBoxFunction :
    ContinuousOn (fun q : ℝ × ℝ => masslessBoxFunction q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  rw [Set.mem_Ioi] at hu hv
  have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, v), 1 / 2 * u ≤ q.1 ∧ 1 / 2 * v ≤ q.2 :=
    (continuous_fst.continuousAt.eventually (le_mem_nhds (by linarith : 1 / 2 * u < u))).and
      (continuous_snd.continuousAt.eventually (le_mem_nhds (by linarith : 1 / 2 * v < v)))
  have h : ContinuousAt (fun q : ℝ × ℝ => ∫ t in feynmanParameterOctant,
      masslessBoxFunctionIntegrand q.1 q.2 t) (u, v) := by
    refine continuousAt_of_dominated
      (bound := fun t => ((1 / 2 : ℝ) ^ 2)⁻¹ * masslessBoxFunctionIntegrand u v t)
      (Filter.Eventually.of_forall fun q =>
        (measurable_masslessBoxFunctionIntegrand q.1 q.2).aestronglyMeasurable) ?_
      ((integrableOn_masslessBoxFunctionIntegrand hu hv).const_mul _) ?_
    · filter_upwards [hn] with q hq
      filter_upwards [ae_restrict_mem measurableSet_feynmanParameterOctant] with t ht
      rw [Real.norm_of_nonneg (masslessBoxFunctionIntegrand_nonneg q.1 q.2 t)]
      exact masslessBoxFunctionIntegrand_le_mul (by norm_num) (by norm_num) hu.le hv.le
        hq.1 hq.2 ht
    · filter_upwards [ae_restrict_mem measurableSet_feynmanParameterOctant] with t ht
      have ht' := masslessBoxFunctionIntegrand_pos hu.le hv.le ht
      simp only [masslessBoxFunctionIntegrand_eq] at ht' ⊢
      exact ContinuousAt.inv₀ (by fun_prop) (inv_pos.mp ht').ne'
  exact h.continuousWithinAt

/-!

## E. Integrating out the first Feynman parameter

-/

/-- For conformal cross-ratios that are not negative, integrating the integrand of the
massless box function over all positive values of the first Feynman parameter gives the
inverse of the product of two polynomials in the other two Feynman parameters, the components
of `s`. -/
lemma lintegral_Ioi_masslessBoxFunctionIntegrand (hu : 0 ≤ u) (hv : 0 ≤ v) {s : ℝ × ℝ}
    (hs : s ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (masslessBoxFunctionIntegrand u v (x, s)) =
      ENNReal.ofReal (((1 + s.1 + s.2) * (s.1 + v * s.2 + u * s.1 * s.2))⁻¹) := by
  obtain ⟨h1, h2⟩ := hs
  rw [Set.mem_Ioi] at h1 h2
  have hA : 0 < 1 + s.1 + s.2 := by positivity
  have hB : 0 < s.1 + v * s.2 + u * s.1 * s.2 := by positivity
  have h := lintegral_Ioi_scalarPropagator_add_mul_pow hA hB 0
  simp only [scalarPropagator_eq_inv, zero_add, Nat.cast_zero, pow_one, div_one, inv_pow] at h
  rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hA.le), ← h]
  refine lintegral_congr fun x => ?_
  simp only [masslessBoxFunctionIntegrand_eq]
  congr 3
  ring

/-- For conformal cross-ratios that are not negative, the massless box function is the
integral over two positive Feynman parameters, the components of `s`, of the inverse of the
product of two polynomials in them. If the integral diverges Lean returns zero for both. -/
lemma masslessBoxFunction_eq_integral_Ioi_prod_Ioi (hu : 0 ≤ u) (hv : 0 ≤ v) :
    masslessBoxFunction u v = ∫ s in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      ((1 + s.1 + s.2) * (s.1 + v * s.2 + u * s.1 * s.2))⁻¹ := by
  have hm : Measurable fun t : ℝ × ℝ × ℝ =>
      ENNReal.ofReal (masslessBoxFunctionIntegrand u v t) := by fun_prop
  have hQ : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hs : ∫⁻ t in feynmanParameterOctant,
        ENNReal.ofReal (masslessBoxFunctionIntegrand u v t) =
      ∫⁻ s in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (((1 + s.1 + s.2) * (s.1 + v * s.2 + u * s.1 * s.2))⁻¹) := by
    rw [feynmanParameterOctant_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hm.aemeasurable]
    exact setLIntegral_congr_fun hQ fun s hs =>
      lintegral_Ioi_masslessBoxFunctionIntegrand hu hv hs
  rw [masslessBoxFunction_eq, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (masslessBoxFunctionIntegrand_nonneg u v))
      (measurable_masslessBoxFunctionIntegrand u v).aestronglyMeasurable, hs,
    integral_eq_lintegral_of_nonneg_ae ?_ (Measurable.aestronglyMeasurable (by fun_prop))]
  filter_upwards [ae_restrict_mem hQ] with s hs
  obtain ⟨h1, h2⟩ := hs
  rw [Set.mem_Ioi] at h1 h2
  positivity

end FeynmanParametrisation
