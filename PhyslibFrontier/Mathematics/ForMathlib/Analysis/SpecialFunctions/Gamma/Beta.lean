/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!

# The Beta integral over the half line

## i. Overview

When the propagators of a Feynman or Witten diagram are written with Schwinger parameters, the
integral over the ratio of two parameters is the Beta function as an integral over the positive
half line. This file evaluates that integral, which gives such a diagram its Gamma functions.

The Beta function of two positive real numbers `u` and `v` is `Γ(u) Γ(v) / Γ(u + v)`. Mathlib
gives it as an integral over the unit interval. Here it is the integral of
`x ^ (u − 1) (1 + x) ^ (−(u + v))` over the positive half line. That integral diverges when `u`
or `v` is not positive.

## ii. Key results

- `Real.lintegral_rpow_mul_one_add_rpow_Ioi` : the Beta integral over the half line, as a lower
  Lebesgue integral.
- `Real.integrableOn_rpow_mul_one_add_rpow_Ioi` : its integrand is integrable.
- `Real.integral_rpow_mul_one_add_rpow_Ioi` : the Beta integral over the half line.
- `Real.lintegral_rpow_mul_one_add_rpow_Ioi_eq_top` : the integral is infinite when one of its two
  parameters is not positive.

## iii. Table of contents

- A. The Beta integral over the half line
- B. Divergence of the Beta integral

## iv. References

* Wikipedia contributors, Beta function, section "Other identities and formulas", the Beta
  function as an integral over the positive half line.
  <https://en.wikipedia.org/wiki/Beta_function#Other_identities_and_formulas>.
  [ref: wikipedia_beta_function]

-/

@[expose] public section

open MeasureTheory Set

namespace Real

variable {u v : ℝ}

/-!

## A. The Beta integral over the half line

-/

/-- The lower Lebesgue integral of `x ^ (u - 1) * (1 + x) ^ (-(u + v))` over the positive half
line is the Beta function `Γ(u) Γ(v) / Γ(u + v)`, for positive `u` and `v`. -/
lemma lintegral_rpow_mul_one_add_rpow_Ioi (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (u - 1) * (1 + x) ^ (-(u + v))) =
      ENNReal.ofReal (Gamma u * Gamma v / Gamma (u + v)) := by
  have hG : 0 < Gamma (u + v) := Gamma_pos_of_pos (add_pos hu hv)
  have h₁ : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Gamma (u + v)) * ENNReal.ofReal (x ^ (u - 1) * (1 + x) ^ (-(u + v))) =
      ∫⁻ w in Ioi 0, ENNReal.ofReal (x ^ (u - 1) * (w ^ (u + v - 1) * exp (-((1 + x) * w)))) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hI : ∫ w in Ioi 0, x ^ (u - 1) * (w ^ (u + v - 1) * exp (-((1 + x) * w))) =
        Gamma (u + v) * (x ^ (u - 1) * (1 + x) ^ (-(u + v))) := by
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (add_pos hu hv) (by positivity),
        one_div, inv_rpow (by positivity), rpow_neg (by positivity)]
      ring
    rw [← ENNReal.ofReal_mul hG.le, ← hI]
    exact ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero (by rw [hI]; positivity))
      ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) => by positivity)
  have h₂ : ∀ w ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (u - 1) * (w ^ (u + v - 1) * exp (-((1 + x) * w)))) =
      ENNReal.ofReal (Gamma u * (exp (-w) * w ^ (v - 1))) := by
    intro w hw
    have hw0 : 0 < w := hw
    have hI : ∫ x in Ioi 0, x ^ (u - 1) * (w ^ (u + v - 1) * exp (-((1 + x) * w))) =
        Gamma u * (exp (-w) * w ^ (v - 1)) := by
      have h (x : ℝ) : x ^ (u - 1) * (w ^ (u + v - 1) * exp (-((1 + x) * w))) =
          w ^ (u + v - 1) * exp (-w) * (x ^ (u - 1) * exp (-(w * x))) := by
        rw [show -((1 + x) * w) = -w + -(w * x) by ring, exp_add]
        ring
      simp_rw [h]
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hu hw0, one_div,
        inv_rpow hw0.le, show u + v - 1 = v - 1 + u by ring, rpow_add hw0]
      field_simp
    rw [← hI]
    exact (ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero (by rw [hI]; positivity))
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => by positivity)).symm
  have h₃ : ∫ w in Ioi 0, Gamma u * (exp (-w) * w ^ (v - 1)) = Gamma u * Gamma v := by
    rw [integral_const_mul, Gamma_eq_integral hv]
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x w => ENNReal.ofReal (x ^ (u - 1) * (w ^ (u + v - 1) * exp (-((1 + x) * w)))))
    (by
      refine Measurable.aemeasurable ?_
      simp only [Function.uncurry_def]
      fun_prop)
  rw [ENNReal.ofReal_div_of_pos hG,
    ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hG).ne' ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr_fun measurableSet_Ioi h₁,
    hswap, setLIntegral_congr_fun measurableSet_Ioi h₂, ← h₃]
  exact (ofReal_integral_eq_lintegral_ofReal
    (.of_integral_ne_zero (h₃.trans_ne (mul_pos (Gamma_pos_of_pos hu) (Gamma_pos_of_pos hv)).ne'))
    ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) =>
      mul_nonneg (Gamma_pos_of_pos hu).le (by positivity))).symm

/-- The integrand `x ^ (u - 1) * (1 + x) ^ (-(u + v))` of the Beta integral over the positive half
line is integrable, for positive `u` and `v`. -/
lemma integrableOn_rpow_mul_one_add_rpow_Ioi (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ => x ^ (u - 1) * (1 + x) ^ (-(u + v))) (Ioi 0) := by
  refine (lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => by positivity)).mp ?_
  rw [lintegral_rpow_mul_one_add_rpow_Ioi hu hv]
  exact ENNReal.ofReal_ne_top

/-- The integral of `x ^ (u - 1) * (1 + x) ^ (-(u + v))` over the positive half line is the Beta
function `Γ(u) Γ(v) / Γ(u + v)`, for positive `u` and `v`. -/
lemma integral_rpow_mul_one_add_rpow_Ioi (hu : 0 < u) (hv : 0 < v) :
    ∫ x in Ioi 0, x ^ (u - 1) * (1 + x) ^ (-(u + v)) = Gamma u * Gamma v / Gamma (u + v) := by
  have hpos : 0 < Gamma u * Gamma v / Gamma (u + v) :=
    div_pos (mul_pos (Gamma_pos_of_pos hu) (Gamma_pos_of_pos hv))
      (Gamma_pos_of_pos (add_pos hu hv))
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => by positivity)) hpos.le,
    ← lintegral_rpow_mul_one_add_rpow_Ioi hu hv]
  exact ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_one_add_rpow_Ioi hu hv)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => by positivity)

/-!

## B. Divergence of the Beta integral

-/

/-- The lower Lebesgue integral of `x ^ (u - 1) * (1 + x) ^ (-(u + v))` over the positive half
line is infinite when `u ≤ 0` or `v ≤ 0`. -/
lemma lintegral_rpow_mul_one_add_rpow_Ioi_eq_top (h : u ≤ 0 ∨ v ≤ 0) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (u - 1) * (1 + x) ^ (-(u + v))) = ⊤ := by
  have hw (w : ℝ) (h₁ : 1 ≤ w) (h₂ : w ≤ 2) : (2 : ℝ) ^ (-|u + v|) ≤ w ^ (-(u + v)) :=
    (rpow_le_rpow_of_nonpos (by linarith) h₂ (neg_nonpos.mpr (abs_nonneg _))).trans
      (rpow_le_rpow_of_exponent_le h₁ (neg_le_neg (le_abs_self _)))
  have hc : ENNReal.ofReal ((2 : ℝ) ^ (-|u + v|)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine top_unique ?_
  rcases h with h | h
  · calc (⊤ : ENNReal)
        = ∫⁻ x in Ioo 0 1, ENNReal.ofReal (2 ^ (-|u + v|)) * ENNReal.ofReal (x ^ (u - 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_ofReal_rpow_Ioo_eq_top one_pos (by linarith), ENNReal.mul_top hc]
      _ ≤ ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x ^ (u - 1) * (1 + x) ^ (-(u + v))) :=
          setLIntegral_mono' measurableSet_Ioo fun x hx => by
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hw _ (by linarith [hx.1]) (by linarith [hx.2])) (rpow_nonneg hx.1.le _))
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  · calc (⊤ : ENNReal)
        = ∫⁻ x in Ioi 1, ENNReal.ofReal (2 ^ (-|u + v|)) * ENNReal.ofReal (x ^ (-v - 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_ofReal_rpow_Ioi_eq_top one_pos (by linarith), ENNReal.mul_top hc]
      _ ≤ ∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ (u - 1) * (1 + x) ^ (-(u + v))) :=
          setLIntegral_mono' measurableSet_Ioi fun x hx => by
            have hx0 : 0 < x := one_pos.trans hx
            have hx1 : 1 + x = x * (1 + x⁻¹) := by
              rw [mul_add, mul_one, mul_inv_cancel₀ hx0.ne', add_comm]
            rw [← ENNReal.ofReal_mul (by positivity), hx1, mul_rpow hx0.le (by positivity),
              ← mul_assoc, ← rpow_add hx0, show u - 1 + -(u + v) = -v - 1 by ring, mul_comm]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hw _ (by linarith [inv_pos.mpr hx0]) (by linarith [inv_le_one_of_one_le₀ hx.le]))
              (rpow_nonneg hx0.le _))
      _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

end Real
