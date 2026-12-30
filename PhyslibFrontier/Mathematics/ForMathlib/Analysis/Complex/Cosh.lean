/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
/-!

# The hyperbolic cosine on a half-strip

## i. Overview

The hyperbolic cosine takes the right half of the strip between imaginary parts
zero and π bijectively onto the upper half-plane. This gives a single branch of
its inverse without choosing a square root on the whole plane.

## ii. Key results

- `Complex.bijOn_cosh` identifies the image and gives uniqueness on the half-strip.

## iii. Table of contents

- A. The exponential quadratic
- B. The upper half-plane

## iv. References

-/

@[expose] public section

namespace Complex

open Set
open scoped Real

/-!

## A. The exponential quadratic

-/

lemma cosh_eq_iff_exp_sq {z w : ℂ} : cosh z = w ↔ exp z ^ 2 + 1 = 2 * w * exp z := by
  rw [cosh, exp_neg]
  have := exp_ne_zero z
  field_simp

lemma cosh_surjective : Function.Surjective cosh := by
  intro w
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 1) (by decide : 0 < 2)
  have h : (w + d) ^ 2 + 1 = 2 * w * (w + d) := by linear_combination hd
  have hn : w + d ≠ 0 := by
    intro he
    simp [he] at h
  exact ⟨log (w + d), cosh_eq_iff_exp_sq.mpr (by rw [exp_log hn]; exact h)⟩

lemma cosh_eq_cosh_iff_exp_eq {z w : ℂ} :
    cosh z = cosh w ↔ exp z = exp w ∨ exp z = exp (-w) := by
  rw [cosh_eq_iff_exp_sq, ← sub_eq_zero (a := exp z) (b := exp w),
    ← sub_eq_zero (a := exp z) (b := exp (-w)), ← mul_eq_zero, ← sub_eq_zero]
  have h : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh]
  apply eq_iff_eq_of_sub_eq_sub
  simp only [sub_zero]
  linear_combination -h

/-!

## B. The upper half-plane

-/

lemma cosh_re (z : ℂ) : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
  conv_lhs => rw [← re_add_im z, cosh_add, cosh_mul_I, sinh_mul_I,
    ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  simp [-ofReal_cos]

lemma cosh_im (z : ℂ) : (cosh z).im = Real.sinh z.re * Real.sin z.im := by
  conv_lhs => rw [← re_add_im z, cosh_add, cosh_mul_I, sinh_mul_I,
    ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_im, mul_re, add_im, ofReal_im, ofReal_re, I_re, I_im, zero_mul, mul_zero,
    mul_one, zero_add, add_zero]

lemma norm_cosh_sub_one (z : ℂ) : ‖cosh z - 1‖ = Real.cosh z.re - Real.cos z.im := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr
    ((Real.cos_le_one _).trans (Real.one_le_cosh _)))).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.cosh_re, Complex.cosh_im]
  linear_combination -(Real.sin z.im ^ 2) * Real.cosh_sq_sub_sinh_sq z.re +
    (Real.cosh z.re ^ 2 - 1) * Real.sin_sq_add_cos_sq z.im

lemma norm_cosh_add_one (z : ℂ) : ‖cosh z + 1‖ = Real.cosh z.re + Real.cos z.im := by
  have h : 0 ≤ Real.cosh z.re + Real.cos z.im := by
    linarith [Real.one_le_cosh z.re, Real.neg_one_le_cos z.im]
  apply (sq_eq_sq₀ (norm_nonneg _) h).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.cosh_re, Complex.cosh_im]
  linear_combination -(Real.sin z.im ^ 2) * Real.cosh_sq_sub_sinh_sq z.re +
    (Real.cosh z.re ^ 2 - 1) * Real.sin_sq_add_cos_sq z.im

lemma injOn_cosh : InjOn cosh {z : ℂ | 0 < z.re ∧ z.im ∈ Ioo 0 π} := by
  rintro z ⟨hz, hz₀, hzπ⟩ w ⟨hw, hw₀, hwπ⟩ he
  rcases cosh_eq_cosh_iff_exp_eq.mp he with h | h
  · exact exp_inj_of_neg_pi_lt_of_le_pi ((neg_neg_of_pos Real.pi_pos).trans hz₀) hzπ.le
      ((neg_neg_of_pos Real.pi_pos).trans hw₀) hwπ.le h
  · have hr := congrArg norm h
    rw [norm_exp, norm_exp, Real.exp_injective.eq_iff, neg_re] at hr
    exact (hz.not_ge (hr.le.trans (neg_nonpos.mpr hw.le))).elim

lemma bijOn_cosh : BijOn cosh {z : ℂ | 0 < z.re ∧ z.im ∈ Ioo 0 π} {w | 0 < w.im} := by
  refine ⟨?_, injOn_cosh, ?_⟩
  · rintro z ⟨hz, hz₀, hzπ⟩
    exact show 0 < (cosh z).im by
      rw [cosh_im]
      exact mul_pos (Real.sinh_pos_iff.mpr hz) (Real.sin_pos_of_pos_of_lt_pi hz₀ hzπ)
  intro w hw
  obtain ⟨u, hu⟩ := cosh_surjective w
  obtain ⟨v, hv, hvw⟩ : ∃ v : ℂ, 0 ≤ v.re ∧ cosh v = w := by
    rcases le_total 0 u.re with h | h
    · exact ⟨u, h, hu⟩
    · exact ⟨-u, by simpa, by rwa [cosh_neg]⟩
  let z := log (exp v)
  have he : cosh z = w := (cosh_eq_cosh_iff_exp_eq.mpr
    (Or.inl (exp_log (exp_ne_zero v)))).trans hvw
  have hr : 0 ≤ z.re := by simpa [z, log_re, norm_exp] using hv
  have hl : -π < z.im := by rw [log_im (exp v)]; exact neg_pi_lt_arg _
  have hu' : z.im ≤ π := by rw [log_im (exp v)]; exact arg_le_pi _
  have hp : 0 < Real.sinh z.re * Real.sin z.im := by rw [← cosh_im, he]; exact hw
  have hs := pos_of_mul_pos_right hp (Real.sinh_nonneg_iff.mpr hr)
  refine ⟨z, ⟨Real.sinh_pos_iff.mp (pos_of_mul_pos_left hp hs.le), ?_, ?_⟩, he⟩
  · exact lt_of_not_ge fun h => hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h hl.le)
  · exact hu'.lt_of_ne fun h => hs.ne' (by rw [h, Real.sin_pi])

end Complex
