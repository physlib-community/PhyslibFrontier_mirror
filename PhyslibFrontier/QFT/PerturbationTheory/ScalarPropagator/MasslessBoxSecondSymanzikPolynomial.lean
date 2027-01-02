/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.FeynmanParameterOctant
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.MasslessBoxIntegral
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.PowerIntegral
public import PhyslibFrontier.SpaceAndTime.Space.ConformalCrossRatio
/-!

# The second Symanzik polynomial of the massless box integral

## i. Overview

The massless box integral is an integral over a point of four-dimensional Euclidean space, the
integration point, of four propagators joining it to the external points. After Feynman
parametrisation, the integral over the integration point is that of a power of a single
propagator. Completing the square in the integration point leaves a polynomial in the Feynman
parameters, the second Symanzik polynomial of the box. It is the sum over pairs of external
points of the product of their two Feynman parameters times their squared distance. The box
integral is then `π ^ 2` times the integral of the inverse square of this polynomial over the
Feynman parameters. We fix the Feynman parameter of the first external point to one.

Rescaling each Feynman parameter by a ratio of squared distances takes a ratio of squared
distances out of the polynomial. What remains depends on the external points only through
their two conformal cross-ratios.

## ii. Key results

- `FeynmanParametrisation.masslessBoxSecondSymanzikPolynomial` is the polynomial.
- `FeynmanParametrisation.masslessBoxIntegral_eq_integral_feynmanParameterOctant` is the
  Feynman parameter representation of the box integral.
- `FeynmanParametrisation.integrableOn_masslessBoxSecondSymanzikPolynomial_sq_inv` is the
  convergence of the integral over the Feynman parameters for distinct external points.
- `FeynmanParametrisation.masslessBoxSecondSymanzikPolynomial_div_mul` writes the polynomial,
  in rescaled Feynman parameters, through the two conformal cross-ratios of the external points.

## iii. Table of contents

- A. The second Symanzik polynomial
- B. Completing the square in the integration point
- C. The Feynman parameter representation
- D. Feynman parameters rescaled to the conformal cross-ratios

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 2, equations (7) to (9), the
  Feynman parameter representation and the two graph polynomials.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S2>. [ref: bogner_weinzierl_2010]
* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 4.1.1, equations
  (4.2) to (4.5), the parametric representation of the cross diagram.
  <https://ar5iv.labs.arxiv.org/html/2201.09626#S4.SS1>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace FeynmanParametrisation

/-!

## A. The second Symanzik polynomial

-/

/-- The second Symanzik polynomial of the massless box integral with external points `p i`,
with the Feynman parameter of `p 0` fixed to one. The Feynman parameters of `p 1`, `p 2` and
`p 3` are the three components of `a`. Each pair of external points contributes the product of
its two Feynman parameters times its squared distance. -/
def masslessBoxSecondSymanzikPolynomial (p : Fin 4 → Space 4) (a : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * ‖p 0 - p 1‖ ^ 2 + a.2.1 * ‖p 0 - p 2‖ ^ 2 + a.2.2 * ‖p 0 - p 3‖ ^ 2 +
    a.1 * a.2.1 * ‖p 1 - p 2‖ ^ 2 + a.1 * a.2.2 * ‖p 1 - p 3‖ ^ 2 +
    a.2.1 * a.2.2 * ‖p 2 - p 3‖ ^ 2

variable {p : Fin 4 → Space 4} {a : ℝ × ℝ × ℝ}

lemma masslessBoxSecondSymanzikPolynomial_eq (p : Fin 4 → Space 4) (a : ℝ × ℝ × ℝ) :
    masslessBoxSecondSymanzikPolynomial p a =
      a.1 * ‖p 0 - p 1‖ ^ 2 + a.2.1 * ‖p 0 - p 2‖ ^ 2 + a.2.2 * ‖p 0 - p 3‖ ^ 2 +
        a.1 * a.2.1 * ‖p 1 - p 2‖ ^ 2 + a.1 * a.2.2 * ‖p 1 - p 3‖ ^ 2 +
        a.2.1 * a.2.2 * ‖p 2 - p 3‖ ^ 2 := rfl

@[fun_prop]
lemma measurable_masslessBoxSecondSymanzikPolynomial (p : Fin 4 → Space 4) :
    Measurable (masslessBoxSecondSymanzikPolynomial p) := by
  rw [funext (masslessBoxSecondSymanzikPolynomial_eq p)]
  fun_prop

/-- For distinct external points and positive Feynman parameters, the second Symanzik
polynomial of the massless box integral is positive. -/
lemma masslessBoxSecondSymanzikPolynomial_pos (hp : Function.Injective p)
    (ha : a ∈ feynmanParameterOctant) : 0 < masslessBoxSecondSymanzikPolynomial p a := by
  obtain ⟨h1, h2, h3⟩ := mem_feynmanParameterOctant.mp ha
  have h : 0 < a.1 * ‖p 0 - p 1‖ ^ 2 := mul_pos h1
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne (by decide)))) 2)
  rw [masslessBoxSecondSymanzikPolynomial_eq]
  linarith [(by positivity : 0 ≤ a.2.1 * ‖p 0 - p 2‖ ^ 2),
    (by positivity : 0 ≤ a.2.2 * ‖p 0 - p 3‖ ^ 2),
    (by positivity : 0 ≤ a.1 * a.2.1 * ‖p 1 - p 2‖ ^ 2),
    (by positivity : 0 ≤ a.1 * a.2.2 * ‖p 1 - p 3‖ ^ 2),
    (by positivity : 0 ≤ a.2.1 * a.2.2 * ‖p 2 - p 3‖ ^ 2)]

/-!

## B. Completing the square in the integration point

-/

/-- The sum of the four denominators of the massless box integral weighted by their Feynman
parameters, multiplied by the sum of the Feynman parameters, is a complete square in the
integration point `X` plus the second Symanzik polynomial. -/
lemma norm_sq_add_masslessBoxSecondSymanzikPolynomial (p : Fin 4 → Space 4) (a : ℝ × ℝ × ℝ)
    (X : Space 4) :
    ‖(1 + a.1 + a.2.1 + a.2.2) • X - (p 0 + a.1 • p 1 + a.2.1 • p 2 + a.2.2 • p 3)‖ ^ 2 +
        masslessBoxSecondSymanzikPolynomial p a =
      (1 + a.1 + a.2.1 + a.2.2) * (‖X - p 0‖ ^ 2 + a.1 * ‖X - p 1‖ ^ 2 +
        a.2.1 * ‖X - p 2‖ ^ 2 + a.2.2 * ‖X - p 3‖ ^ 2) := by
  have h : (1 + a.1 + a.2.1 + a.2.2) • X - (p 0 + a.1 • p 1 + a.2.1 • p 2 + a.2.2 • p 3) =
      (X - p 0) + a.1 • (X - p 1) + a.2.1 • (X - p 2) + a.2.2 • (X - p 3) := by module
  rw [h, masslessBoxSecondSymanzikPolynomial_eq, ← sub_sub_sub_cancel_left (p 1) (p 0) X,
    ← sub_sub_sub_cancel_left (p 2) (p 0) X, ← sub_sub_sub_cancel_left (p 3) (p 0) X,
    ← sub_sub_sub_cancel_left (p 2) (p 1) X, ← sub_sub_sub_cancel_left (p 3) (p 1) X,
    ← sub_sub_sub_cancel_left (p 3) (p 2) X]
  generalize X - p 0 = v₀, X - p 1 = v₁, X - p 2 = v₂, X - p 3 = v₃
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm v₀ v₁,
    real_inner_comm v₀ v₂, real_inner_comm v₀ v₃, real_inner_comm v₁ v₂, real_inner_comm v₁ v₃,
    real_inner_comm v₂ v₃]
  ring

/-- For distinct external points and positive Feynman parameters, the integral over
four-dimensional Euclidean space of the fourth power of the propagator whose denominator is the
sum of the four denominators of the massless box integral weighted by their Feynman parameters
is `π ^ 2 / 6` divided by the square of the second Symanzik polynomial. -/
lemma lintegral_scalarPropagator_pow_four_of_mem_feynmanParameterOctant
    (hp : Function.Injective p) (ha : a ∈ feynmanParameterOctant) :
    ∫⁻ X, ENNReal.ofReal (scalarPropagator (‖X - p 0‖ ^ 2 + a.1 * ‖X - p 1‖ ^ 2 +
        a.2.1 * ‖X - p 2‖ ^ 2 + a.2.2 * ‖X - p 3‖ ^ 2) ^ 4) =
      ENNReal.ofReal (π ^ 2 / 6 * (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := mem_feynmanParameterOctant.mp ha
  have hQ := masslessBoxSecondSymanzikPolynomial_pos hp ha
  have hA : 0 < 1 + a.1 + a.2.1 + a.2.2 := by positivity
  set A := 1 + a.1 + a.2.1 + a.2.2
  set c := A⁻¹ • (p 0 + a.1 • p 1 + a.2.1 • p 2 + a.2.2 • p 3) with hc
  have hX : ∀ X : Space 4, scalarPropagator (‖X - p 0‖ ^ 2 + a.1 * ‖X - p 1‖ ^ 2 +
      a.2.1 * ‖X - p 2‖ ^ 2 + a.2.2 * ‖X - p 3‖ ^ 2) ^ 4 = (A ^ 4)⁻¹ *
      scalarPropagator (‖X - c‖ ^ 2 + masslessBoxSecondSymanzikPolynomial p a / A ^ 2) ^ 4 := by
    intro X
    have hsq := norm_sq_add_masslessBoxSecondSymanzikPolynomial p a X
    rw [← smul_inv_smul₀ hA.ne' (p 0 + a.1 • p 1 + a.2.1 • p 2 + a.2.2 • p 3), ← hc,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hA.le, mul_pow] at hsq
    rw [show ‖X - p 0‖ ^ 2 + a.1 * ‖X - p 1‖ ^ 2 + a.2.1 * ‖X - p 2‖ ^ 2 +
        a.2.2 * ‖X - p 3‖ ^ 2 =
        A * (‖X - c‖ ^ 2 + masslessBoxSecondSymanzikPolynomial p a / A ^ 2) by
      field_simp
      linarith]
    simp only [scalarPropagator_eq_inv, mul_inv, mul_pow, inv_pow]
  simp_rw [hX, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hA.le 4))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_scalarPropagator_norm_sub_sq_add_pow_four c (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [scalarPropagator_eq_inv]
  field_simp

/-!

## C. The Feynman parameter representation

-/

/-- The massless scalar box integral with distinct external points is `π ^ 2` times the
integral over positive Feynman parameters of the inverse square of its second Symanzik
polynomial, with the Feynman parameter of the first external point fixed to one. -/
lemma masslessBoxIntegral_eq_integral_feynmanParameterOctant (hp : Function.Injective p) :
    masslessBoxIntegral p = π ^ 2 * ∫ a in feynmanParameterOctant,
      (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹ := by
  let F : Space 4 → ℝ × ℝ × ℝ → ENNReal := fun X a => ENNReal.ofReal
    (scalarPropagator (‖X - p 0‖ ^ 2 + a.1 * ‖X - p 1‖ ^ 2 + a.2.1 * ‖X - p 2‖ ^ 2 +
      a.2.2 * ‖X - p 3‖ ^ 2) ^ 4)
  have hF : Measurable (Function.uncurry F) := by fun_prop
  have hae : ∀ᵐ X : Space 4, ENNReal.ofReal (masslessBoxIntegrand p X) =
      6 * ∫⁻ a in feynmanParameterOctant, F X a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      ((Set.finite_range p).measure_zero volume)] with X hX
    exact (six_mul_lintegral_feynmanParameterOctant_scalarPropagator_pow
      (D := fun i => ‖X - p i‖ ^ 2) fun i => pow_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr fun h => hX ⟨i, h.symm⟩)) 2).symm
  have hQ : ∀ a : ℝ × ℝ × ℝ, 0 ≤ (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹ :=
    fun a => by positivity
  rw [masslessBoxIntegral_eq_toReal_lintegral, lintegral_congr_ae hae,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_lintegral_swap hF.aemeasurable,
    setLIntegral_congr_fun measurableSet_feynmanParameterOctant fun a ha =>
      lintegral_scalarPropagator_pow_four_of_mem_feynmanParameterOctant hp ha]
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ π ^ 2 / 6)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hQ)
      (by fun_prop : Measurable fun a : ℝ × ℝ × ℝ =>
        (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹).aestronglyMeasurable,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- For distinct external points, the integral over positive Feynman parameters of the inverse
square of the second Symanzik polynomial of the massless box integral converges. -/
lemma integrableOn_masslessBoxSecondSymanzikPolynomial_sq_inv (hp : Function.Injective p) :
    IntegrableOn (fun a => (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹)
      feynmanParameterOctant := by
  by_contra h
  have he := masslessBoxIntegral_eq_integral_feynmanParameterOctant hp
  rw [integral_undef h, mul_zero] at he
  exact (masslessBoxIntegral_pos hp).ne' he

/-!

## D. Feynman parameters rescaled to the conformal cross-ratios

-/

/-- With each Feynman parameter rescaled by a ratio of squared distances between the external
points, the second Symanzik polynomial of the massless box integral is a ratio of squared
distances times a polynomial in the new parameters, the components of `t`, whose coefficients
are one or a conformal cross-ratio of the external points. -/
lemma masslessBoxSecondSymanzikPolynomial_div_mul (hp : Function.Injective p) (t : ℝ × ℝ × ℝ) :
    masslessBoxSecondSymanzikPolynomial p
        (‖p 0 - p 2‖ ^ 2 / ‖p 1 - p 2‖ ^ 2 * t.1, ‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 2‖ ^ 2 * t.2.1,
          ‖p 0 - p 1‖ ^ 2 / ‖p 1 - p 3‖ ^ 2 * t.2.2) =
      ‖p 0 - p 1‖ ^ 2 * ‖p 0 - p 2‖ ^ 2 / ‖p 1 - p 2‖ ^ 2 *
        (t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 +
          Space.conformalCrossRatio (p 0) (p 3) (p 2) (p 1) * t.2.2 +
          Space.conformalCrossRatio (p 0) (p 1) (p 2) (p 3) * t.2.1 * t.2.2) := by
  have h (i j : Fin 4) (hij : i ≠ j) : ‖p i - p j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne hij))
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  rw [masslessBoxSecondSymanzikPolynomial_eq, Space.conformalCrossRatio_eq,
    Space.conformalCrossRatio_eq, norm_sub_rev (p 2) (p 1), norm_sub_rev (p 3) (p 1)]
  field_simp
  ring

end FeynmanParametrisation
