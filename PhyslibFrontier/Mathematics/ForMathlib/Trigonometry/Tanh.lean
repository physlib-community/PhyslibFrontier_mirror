/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-!

# The hyperbolic tangent

## i. Overview

The hyperbolic tangent is non-negative exactly on the non-negative real numbers. It rises by at
most `2 * tanh a` over any interval of length `2 * a`. The largest rise is over the interval
centred at zero. One minus its square is the inverse square of the hyperbolic cosine.

## ii. Key results

- `Real.tanh_nonneg_iff` : `tanh x` is non-negative exactly when `x` is.
- `Real.tanh_add_sub_tanh_sub_le` : for `0 ≤ a`, the rise of `tanh` from `u - a` to `u + a` is at
  most `2 * tanh a`.
- `Real.one_sub_tanh_sq` : `1 - tanh x ^ 2 = 1 / cosh x ^ 2`.

## iii. Table of contents

- A. Sign
- B. Rise over an interval
- C. Relations to the hyperbolic cosine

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

/-- The hyperbolic tangent is non-negative exactly on the non-negative real axis. -/
@[simp] lemma tanh_nonneg_iff {x : ℝ} : 0 ≤ tanh x ↔ 0 ≤ x := by
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos x), zero_mul, sinh_nonneg_iff]

/-! ## B. Rise over an interval -/

/-- Among intervals of fixed length, the hyperbolic tangent rises most over the one
centred at zero. -/
lemma tanh_add_sub_tanh_sub_le {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    tanh (u + a) - tanh (u - a) ≤ 2 * tanh a := by
  have hcosh : cosh a ^ 2 ≤ cosh (u + a) * cosh (u - a) := by
    rw [cosh_add, cosh_sub, ← sq_sub_sq, mul_pow, mul_pow, cosh_sq u, cosh_sq a]
    linarith only [sq_nonneg (sinh u)]
  have hsinh : sinh (u + a) * cosh (u - a) - cosh (u + a) * sinh (u - a) =
      2 * sinh a * cosh a := by
    rw [← sinh_sub, add_sub_sub_cancel, ← two_mul, sinh_two_mul]
  have hsinh₀ : 0 ≤ sinh a := sinh_nonneg_iff.2 ha
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    div_sub_div _ _ (cosh_pos _).ne' (cosh_pos _).ne', hsinh, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _)]
  rw [mul_assoc (2 * sinh a), ← sq]
  exact mul_le_mul_of_nonneg_left hcosh (mul_nonneg zero_le_two hsinh₀)

/-! ## C. Relations to the hyperbolic cosine -/

lemma sinh_eq_tanh_mul_cosh (x : ℝ) : sinh x = tanh x * cosh x := by
  rw [tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (cosh_pos x).ne']

lemma one_sub_tanh_sq (x : ℝ) : 1 - tanh x ^ 2 = 1 / cosh x ^ 2 := by
  have h := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq]
  field_simp
  ring

end Real
