/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
/-!

# The linear approximation of the exponential on the imaginary axis

## i. Overview

For a real number `x`, the complex exponential `exp (I * x)` is close to `1 + I * x` when `x` is
small. Here `I` is the imaginary unit. The error is at most `x ^ 2` in magnitude for every `x`.

## ii. Key results

- `Complex.norm_exp_I_mul_ofReal_sub_one_sub_I_mul_ofReal_le` : `exp (I * x)` differs from
  `1 + I * x` by at most `x ^ 2` in magnitude.

## iii. Table of contents

- A. The quadratic error bound

## iv. References

-/

@[expose] public section

namespace Complex

/-!

## A. The quadratic error bound

-/

/-- For every real number `x`, `exp (I * x)` differs from `1 + I * x` by at most `x ^ 2` in
magnitude, where `I` is the imaginary unit. -/
lemma norm_exp_I_mul_ofReal_sub_one_sub_I_mul_ofReal_le (x : ℝ) :
    ‖exp (I * x) - 1 - I * x‖ ≤ x ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => exp (I * s) - 1 - I * s)
      (I * (exp (I * t) - 1)) t := by
    have h : HasDerivAt (fun s : ℝ => I * (s : ℂ)) I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul I
    exact ((h.cexp.sub_const 1).sub h).congr_deriv (by ring)
  have hb : ∀ t ∈ Set.uIcc 0 x, ‖I * (exp (I * t) - 1)‖ ≤ |x| := by
    intro t ht
    rw [norm_mul, norm_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    simpa using Set.abs_sub_left_of_mem_uIcc ht
  have h := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [← sq] using h

end Complex
