/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
/-!

# The square root of a shifted square is Lipschitz

## i. Overview

For a fixed nonnegative constant `c`, the function sending `x` to `√(c + x ^ 2)` is
Lipschitz with constant one. It is the length of the vector `(√c, x)` in the plane. So it changes
by at most `|x - y|` when `x` changes to `y`, by the reverse triangle inequality.

## ii. Key results

- `Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le` : the difference of two such square roots is at most
  the difference of the variables in magnitude.

## iii. Table of contents

- A. The Lipschitz bound

## iv. References

* Wikipedia contributors, Triangle inequality, section "Reverse triangle inequality".
  <https://en.wikipedia.org/wiki/Triangle_inequality#Reverse_triangle_inequality>.
  [ref: wikipedia_triangle_inequality]

-/

@[expose] public section

namespace Real

/-!

## A. The Lipschitz bound

-/

/-- For a nonnegative constant `c`, the map `x ↦ √(c + x ^ 2)` is Lipschitz with constant one. -/
lemma abs_sqrt_add_sq_sub_sqrt_add_sq_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    |√(c + x ^ 2) - √(c + y ^ 2)| ≤ |x - y| := by
  have hu : √(c + x ^ 2) ^ 2 = c + x ^ 2 := Real.sq_sqrt (by positivity)
  have hw : √(c + y ^ 2) ^ 2 = c + y ^ 2 := Real.sq_sqrt (by positivity)
  have hxu : |x| ≤ √(c + x ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg c])
  have hyw : |y| ≤ √(c + y ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg c])
  have hu₀ := Real.sqrt_nonneg (c + x ^ 2)
  have hw₀ := Real.sqrt_nonneg (c + y ^ 2)
  rcases (add_nonneg hu₀ hw₀).eq_or_lt with h | h
  · rw [show √(c + x ^ 2) = 0 by linarith, show √(c + y ^ 2) = 0 by linarith, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [← mul_le_mul_iff_of_pos_right h]
    calc |√(c + x ^ 2) - √(c + y ^ 2)| * (√(c + x ^ 2) + √(c + y ^ 2))
        = |x - y| * |x + y| := by
          rw [← abs_of_pos h, ← abs_mul, ← abs_mul]
          congr 1
          linear_combination hu - hw
      _ ≤ |x - y| * (√(c + x ^ 2) + √(c + y ^ 2)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (add_le_add hxu hyw)) (abs_nonneg _)

end Real
