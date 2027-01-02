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

## ii. Key results

- `FeynmanParametrisation.masslessBoxFunction` is the function of the two cross-ratios.
- `FeynmanParametrisation.masslessBoxIntegral_eq_masslessBoxFunction_div` writes the box
  integral through it.

## iii. Table of contents

- A. The box function
- B. The box integral as a function of the cross-ratios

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

namespace FeynmanParametrisation

/-!

## A. The box function

-/

/-- The massless box function of the two conformal cross-ratios `u` and `v` of the four
external points of the massless scalar box integral in four Euclidean dimensions. It is an
integral over three positive Feynman parameters, the components of `t`. If the integral
diverges Lean returns zero. -/
def masslessBoxFunction (u v : ℝ) : ℝ :=
  ∫ t in feynmanParameterOctant,
    ((t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v * t.2.2 + u * t.2.1 * t.2.2) ^ 2)⁻¹

lemma masslessBoxFunction_eq (u v : ℝ) :
    masslessBoxFunction u v = ∫ t in feynmanParameterOctant,
      ((t.1 + t.2.1 + t.1 * t.2.1 + t.1 * t.2.2 + v * t.2.2 + u * t.2.1 * t.2.2) ^ 2)⁻¹ := rfl

/-- The massless box function of the two conformal cross-ratios is never negative. -/
lemma masslessBoxFunction_nonneg (u v : ℝ) : 0 ≤ masslessBoxFunction u v := by
  rw [masslessBoxFunction_eq]
  exact integral_nonneg fun t => by positivity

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
  simp only [masslessBoxSecondSymanzikPolynomial_div_mul hp, mul_pow _ (_ + _), mul_inv] at key
  rw [integral_const_mul, ← masslessBoxFunction_eq] at key
  rw [masslessBoxIntegral_eq_integral_feynmanParameterOctant hp]
  generalize (∫ a in feynmanParameterOctant,
    (masslessBoxSecondSymanzikPolynomial p a ^ 2)⁻¹) = I at key ⊢
  field_simp at key ⊢
  exact key.symm

end FeynmanParametrisation
