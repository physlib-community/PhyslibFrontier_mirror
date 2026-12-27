/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
/-!

# Inequalities for the hyperbolic tangent

## i. Overview

The hyperbolic tangent is non-negative exactly on the non-negative real numbers. It rises by at
most `2 * tanh a` over any interval of length `2 * a`. The largest rise is over the interval
centred at zero.

Physlib's module `Physlib.Mathematics.ForMathlib.Trigonometry.Tanh` gives the derivatives and the
limits of `tanh`. This module adds these two inequalities to them.

## ii. Key results

- `Real.tanh_nonneg_iff` : `tanh x` is non-negative exactly when `x` is.
- `Real.tanh_add_sub_tanh_sub_le` : for `0 ≤ a`, the rise of `tanh` from `u - a` to `u + a` is at
  most `2 * tanh a`.

## iii. Table of contents

- A. Sign
- B. Rise over an interval

## iv. References

* Wikipedia contributors, Hyperbolic functions, section "Exponential definitions" (the hyperbolic
  tangent as `sinh x / cosh x`).
  <https://en.wikipedia.org/wiki/Hyperbolic_functions#Exponential_definitions>.
  [ref: wikipedia_hyperbolic_functions]
* Wikipedia contributors, Hyperbolic functions, section "Useful relations" (the addition formulas
  for `sinh` and `cosh`, used in the proofs).
  <https://en.wikipedia.org/wiki/Hyperbolic_functions#Useful_relations>.
  [ref: wikipedia_hyperbolic_functions]

-/

@[expose] public section

namespace Real

/-! ## A. Sign -/

/-- The hyperbolic tangent of `x` is non-negative exactly when `x` is non-negative. -/
@[simp] lemma tanh_nonneg_iff {x : ℝ} : 0 ≤ tanh x ↔ 0 ≤ x := by
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos x), zero_mul, sinh_nonneg_iff]

/-! ## B. Rise over an interval -/

/-- For `0 ≤ a`, the hyperbolic tangent rises by at most `2 * tanh a` from `u - a` to `u + a`. -/
lemma tanh_add_sub_tanh_sub_le {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    tanh (u + a) - tanh (u - a) ≤ 2 * tanh a := by
  have hcosh : cosh a ^ 2 ≤ cosh (u + a) * cosh (u - a) := by
    rw [cosh_add, cosh_sub]
    nlinarith [cosh_sq u, cosh_sq a, sq_nonneg (sinh u)]
  have hsinh : sinh (u + a) * cosh (u - a) - cosh (u + a) * sinh (u - a) =
      2 * sinh a * cosh a := by
    rw [← sinh_sub, add_sub_sub_cancel, ← two_mul, sinh_two_mul]
  have hsinh₀ : 0 ≤ sinh a := sinh_nonneg_iff.2 ha
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    div_sub_div _ _ (cosh_pos _).ne' (cosh_pos _).ne', hsinh, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left hcosh (mul_nonneg zero_le_two hsinh₀)]

end Real
