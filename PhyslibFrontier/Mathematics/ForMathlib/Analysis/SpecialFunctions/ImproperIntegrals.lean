/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!

# Divergent integrals of real powers

## i. Overview

A Feynman or Witten diagram written with Schwinger parameters converges only for a range of its
scaling dimensions. Outside that range the integral over a Schwinger parameter diverges at zero or
at infinity, as the integral of a power does. This file gives such integrals as lower Lebesgue
integrals, whose value is then infinite.

The integral of `x ^ p` over the interval from `0` to `t` diverges for `p ≤ -1`, and its integral
from `t` to infinity diverges for `-1 ≤ p`. The Gamma integral of `t ^ (a - 1) exp (-(r t))` over
the positive half line diverges for `a ≤ 0`.

## ii. Key results

- `Real.lintegral_ofReal_rpow_Ioo_eq_top` : the integral of a power near zero diverges.
- `Real.lintegral_ofReal_rpow_Ioi_eq_top` : the integral of a power up to infinity diverges.
- `Real.lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top` : the Gamma integral diverges.

## iii. Table of contents

- A. Powers
- B. The Gamma integral

## iv. References

* Wikipedia contributors, Gamma function, section "Main definition", the Gamma integral and where
  it converges.
  <https://en.wikipedia.org/wiki/Gamma_function#Main_definition>.
  [ref: wikipedia_gamma_function]

-/

@[expose] public section

open MeasureTheory Set

namespace Real

variable {p t a : ℝ}

/-!

## A. Powers

-/

/-- The lower Lebesgue integral of `x ^ p` over the interval from `0` to a positive `t` is
infinite, for `p ≤ -1`. -/
lemma lintegral_ofReal_rpow_Ioo_eq_top (ht : 0 < t) (hp : p ≤ -1) :
    ∫⁻ x in Ioo 0 t, ENNReal.ofReal (x ^ p) = ⊤ := by
  by_contra h
  exact hp.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp
    ((lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => rpow_nonneg hx.1.le p)).mp h))

/-- The lower Lebesgue integral of `x ^ p` over the half line from a positive `t` to infinity is
infinite, for `-1 ≤ p`. -/
lemma lintegral_ofReal_rpow_Ioi_eq_top (ht : 0 < t) (hp : -1 ≤ p) :
    ∫⁻ x in Ioi t, ENNReal.ofReal (x ^ p) = ⊤ := by
  by_contra h
  exact hp.not_gt ((integrableOn_Ioi_rpow_iff ht).mp
    ((lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        rpow_nonneg (ht.trans hx).le p)).mp h))

/-!

## B. The Gamma integral

-/

/-- The lower Lebesgue integral of `t ^ (a - 1) * exp (-(r * t))` over the positive half line,
the Gamma integral, is infinite for `a ≤ 0`. -/
lemma lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top (ha : a ≤ 0) (r : ℝ) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ENNReal)
      = ∫⁻ t in Ioo 0 1, ENNReal.ofReal (exp (-|r|)) * ENNReal.ofReal (t ^ (a - 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_ofReal_rpow_Ioo_eq_top one_pos (by linarith),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
    _ ≤ ∫⁻ t in Ioo 0 1, ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
            ((mul_le_mul_of_nonneg_right (le_abs_self r) ht.1.le).trans
              (mul_le_of_le_one_right (abs_nonneg r) ht.2.le)))) (rpow_nonneg ht.1.le _))
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) :=
        lintegral_mono_set Ioo_subset_Ioi_self

end Real
