/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# Solutions of `f'' = k² f` on a half-line

## i. Overview

For `k ≠ 0`, the equation `f'' = k² f` has the two solutions `e^{k x}` and `e^{-k x}`. A solution
on the half-line `x ≥ 0` is fixed by its initial value `f 0` and its initial slope `f' 0`. It is
`f x = cosh (k x) f 0 + sinh (k x) / k · f' 0`.

For `k > 0` the solution `e^{k x}` grows without bound. So a solution that stays bounded on the
half-line is the decaying exponential `f x = e^{-k x} f 0`.

The proof uses the two quantities `e^{a x} (f' x - a f x)` for `a = ± k`. Each is constant
along a solution, and together they give `f`.

## ii. Key results

- `Real.exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq` : `e^{a x} (f' x - a f x)` is constant on
  `[0, ∞)` for a solution of `f'' = a² f`.
- `Real.eq_cosh_mul_add_sinh_div_mul_of_deriv_deriv_eq` : a solution of `f'' = k² f` on `[0, ∞)`
  is `cosh (k x) f 0 + sinh (k x) / k · f' 0`.
- `Real.eq_zero_of_bounded_mul_exp` : a bounded multiple of a growing exponential is zero.
- `Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded` : a bounded solution of `f'' = k² f` on
  `[0, ∞)` is `e^{-k x} f 0`.

## iii. Table of contents

- A. Solutions from their initial values
- B. Bounded solutions

## iv. References

* Wikipedia contributors, Linear differential equation, section Homogeneous equation with constant
  coefficients, subsection Second-order case (the exponential solutions given by the roots of the
  characteristic polynomial, and the solution fixed by the initial values `f 0` and `f' 0`).
  <https://en.wikipedia.org/wiki/Linear_differential_equation#Second-order_case>.
  [ref: wikipedia_linear_differential_equation]

-/

@[expose] public section

namespace Real

open Filter

/-!

## A. Solutions from their initial values

-/

/-- For a twice differentiable solution of `f'' = a² f` on `[0, ∞)`, the quantity
`e^{a x} (f' x - a f x)` is constant on `[0, ∞)`. -/
lemma exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ)
    (h : ∀ x, 0 ≤ x → deriv (deriv f) x = a ^ 2 * f x) {x : ℝ} (hx : 0 ≤ x) :
    exp (a * x) * (deriv f x - a * f x) = deriv f 0 - a * f 0 := by
  have hd (y : ℝ) : HasDerivAt (fun y => exp (a * y) * (deriv f y - a * f y))
      (exp (a * y) * a * (deriv f y - a * f y) +
        exp (a * y) * (deriv (deriv f) y - a * deriv f y)) y := by
    simpa using ((hasDerivAt_id y).const_mul a).exp.fun_mul
      ((hf.differentiable_deriv_two y).hasDerivAt.fun_sub
        ((hf.differentiable two_ne_zero y).hasDerivAt.const_mul a))
  simpa using constant_of_has_deriv_right_zero
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y hy => by
      convert (hd y).hasDerivWithinAt using 1
      rw [h y hy.1]
      ring) x ⟨hx, le_rfl⟩

/-- For `k ≠ 0`, a twice differentiable solution of `f'' = k² f` on `[0, ∞)` with initial value
`f 0` and initial slope `f' 0` is `cosh (k x) f 0 + sinh (k x) / k · f' 0`. -/
lemma eq_cosh_mul_add_sinh_div_mul_of_deriv_deriv_eq {f : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hf : ContDiff ℝ 2 f) (h : ∀ x, 0 ≤ x → deriv (deriv f) x = k ^ 2 * f x) {x : ℝ}
    (hx : 0 ≤ x) : f x = cosh (k * x) * f 0 + sinh (k * x) / k * deriv f 0 := by
  have hu := exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq hf (-k) (by simpa using h) hx
  have hv := exp_mul_mul_deriv_sub_eq_of_deriv_deriv_eq hf k h hx
  rw [neg_mul, exp_neg] at hu
  rw [cosh_eq, sinh_eq, exp_neg]
  field_simp at hu ⊢
  linear_combination exp (k * x) * hu - hv

/-!

## B. Bounded solutions

-/

/-- For `a > 0`, a multiple `c e^{a x}` of the growing exponential that is bounded on `[0, ∞)`
has `c = 0`. -/
lemma eq_zero_of_bounded_mul_exp {a c : ℝ} (ha : 0 < a)
    (h : ∃ C, ∀ x, 0 ≤ x → |c * exp (a * x)| ≤ C) : c = 0 := by
  obtain ⟨C, hC⟩ := h
  by_contra hc
  have ht : Tendsto (fun x => |c| * exp (a * x)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop (abs_pos.mpr hc)
  obtain ⟨x, hx, hCx⟩ := ((eventually_ge_atTop 0).and (ht.eventually_gt_atTop C)).exists
  exact (hC x hx).not_gt (by rwa [abs_mul, abs_of_pos (exp_pos _)])

/-- For `k > 0`, a twice differentiable solution of `f'' = k² f` that is bounded on `[0, ∞)` is
the decaying exponential `e^{-k x} f 0` there. -/
lemma eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ContDiff ℝ 2 f) (h : ∀ x, 0 ≤ x → deriv (deriv f) x = k ^ 2 * f x)
    (hbdd : ∃ C, ∀ x, 0 ≤ x → |f x| ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    f x = exp (-k * x) * f 0 := by
  have hsol {y : ℝ} (hy : 0 ≤ y) :=
    eq_cosh_mul_add_sinh_div_mul_of_deriv_deriv_eq hk.ne' hf h hy
  have h0 : f 0 + deriv f 0 / k = 0 := by
    obtain ⟨C, hC⟩ := hbdd
    refine eq_zero_of_bounded_mul_exp hk ⟨2 * C + |f 0 - deriv f 0 / k|, fun y hy => ?_⟩
    have hgrow : (f 0 + deriv f 0 / k) * exp (k * y) =
        2 * f y - exp (-(k * y)) * (f 0 - deriv f 0 / k) := by
      rw [hsol hy, cosh_eq, sinh_eq]
      ring
    rw [hgrow]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (hC y hy) two_pos.le
    · rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk.le hy)))
  rw [hsol hx, cosh_eq, sinh_eq, neg_mul]
  linear_combination (exp (k * x) - exp (-(k * x))) / 2 * h0

end Real
