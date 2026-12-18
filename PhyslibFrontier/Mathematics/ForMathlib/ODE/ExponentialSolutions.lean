/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# Bounded solutions of `f'' = k² f` on a half-line

## i. Overview

The equation `f'' = k² f`, with `k > 0`, has the two solutions `e^{k x}` and `e^{-k x}`. On the
half-line `x ≥ 0` the first grows without bound. So a solution that stays bounded there is the
decaying exponential `f x = e^{-k x} f 0`.

The proof uses the two quantities `e^{a x} (f' x - a f x)` for `a = ± k`. Each is constant
along a solution. Boundedness then forces the coefficient of the growing exponential to vanish.

## ii. Key results

- `Real.exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq` : `e^{a x} (f' x - a f x)` is constant on
  `[0, ∞)` for a solution of `f'' = a² f`.
- `Real.eq_zero_of_bounded_mul_exp` : a bounded multiple of a growing exponential is zero.
- `Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded` : a bounded solution of `f'' = k² f` on
  `[0, ∞)` is `e^{-k x} f 0`.

## iii. Table of contents

- A. Bounded solutions of `f'' = k² f`

## iv. References

There are no references for this file.

-/

@[expose] public section

namespace Real

/-!

## A. Bounded solutions of `f'' = k² f`

-/

/-- For a twice differentiable solution of `f'' = a² f` on `[0, ∞)`, the quantity
`e^{a x} (f' x - a f x)` is constant on `[0, ∞)`. -/
lemma exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ)
    (h : ∀ x, 0 ≤ x → deriv (deriv f) x = a ^ 2 * f x) {x : ℝ} (hx : 0 ≤ x) :
    exp (a * x) * (deriv f x - a * f x) = deriv f 0 - a * f 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1).mp hf).2.2.differentiable (by norm_num)
  have hd : ∀ y, HasDerivAt (fun y => exp (a * y) * (deriv f y - a * f y))
      (exp (a * y) * a * (deriv f y - a * f y) +
        exp (a * y) * (deriv (deriv f) y - a * deriv f y)) y := fun y =>
    (by simpa using ((hasDerivAt_id y).const_mul a).exp :
      HasDerivAt (fun y => exp (a * y)) (exp (a * y) * a) y).mul
      ((hf2 y).hasDerivAt.sub ((hf1 y).hasDerivAt.const_mul a))
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := x)
    (f := fun y => exp (a * y) * (deriv f y - a * f y))
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y hy => by
      convert (hd y).hasDerivWithinAt using 1
      rw [h y hy.1]
      ring) x ⟨hx, le_rfl⟩
  simpa using hconst

/-- If `c e^{a x}`, with `a > 0`, is bounded on `[0, ∞)`, then `c = 0`. -/
lemma eq_zero_of_bounded_mul_exp {a c : ℝ} (ha : 0 < a)
    (h : ∃ C, ∀ x, 0 ≤ x → |c * exp (a * x)| ≤ C) : c = 0 := by
  obtain ⟨C, hC⟩ := h
  by_contra hc
  have hpos : 0 < |c| := abs_pos.mpr hc
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  have hx : 0 ≤ C / (a * |c|) := by positivity
  have h1 := hC _ hx
  rw [abs_mul, abs_of_pos (exp_pos _)] at h1
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (a * (C / (a * |c|)))) hpos.le
  have h3 : |c| * (a * (C / (a * |c|))) = C := by
    field_simp
  nlinarith

/-- A twice differentiable solution of `f'' = k² f`, with `k > 0`, that is bounded on `[0, ∞)`
is the decaying exponential `f x = e^{-k x} f 0` there. -/
lemma eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ContDiff ℝ 2 f) (h : ∀ x, 0 ≤ x → deriv (deriv f) x = k ^ 2 * f x)
    (hbdd : ∃ C, ∀ x, 0 ≤ x → |f x| ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    f x = exp (-k * x) * f 0 := by
  have hu := fun {y} (hy : 0 ≤ y) =>
    exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq hf (-k) (by simpa using h) hy
  have hv := fun {y} (hy : 0 ≤ y) => exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq hf k h hy
  simp only [neg_mul, sub_neg_eq_add] at hu
  have hinv : ∀ y, exp (k * y) * exp (-(k * y)) = 1 := fun y => by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hu0 : deriv f 0 + k * f 0 = 0 := by
    obtain ⟨C, hC⟩ := hbdd
    refine eq_zero_of_bounded_mul_exp hk ⟨|deriv f 0 - k * f 0| + 2 * k * C, fun y hy => ?_⟩
    have e : (deriv f 0 + k * f 0) * exp (k * y) =
        exp (-(k * y)) * (deriv f 0 - k * f 0) + 2 * k * f y := by
      rw [← hu hy, ← hv hy]
      linear_combination (2 * k * f y) * hinv y
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith))
    · rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC y hy) (by positivity)
  have h1 := hu hx
  have h2 := hv hx
  rw [hu0] at h1
  have hdx : deriv f x + k * f x = 0 :=
    (mul_eq_zero.mp h1).resolve_left (exp_pos _).ne'
  have h3 : exp (k * x) * f x = f 0 := by
    have : -2 * k * (exp (k * x) * f x) = -2 * k * f 0 := by
      rw [show deriv f x = -(k * f x) by linarith, show deriv f 0 = -(k * f 0) by linarith] at h2
      linear_combination h2
    exact mul_left_cancel₀ (mul_neg_of_neg_of_pos (by norm_num) hk).ne this
  rw [← h3, ← mul_assoc, neg_mul, mul_comm (exp _), hinv, one_mul]

end Real
