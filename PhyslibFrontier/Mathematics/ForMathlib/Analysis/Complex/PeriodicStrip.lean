/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Bounded analytic functions on a strip with equal boundary values

## i. Overview

Liouville's theorem says that a bounded analytic function on the complex plane is constant. This
file proves a version for the horizontal strip `0 ≤ Im z ≤ a`. Let `f` be bounded and continuous
on the strip and analytic inside it, and suppose that `f (x + a * I) = f x` for all real `x`. Then
`f` is constant on the real axis.

The proof expands `f` in a Fourier series along each vertical segment of the strip. Cauchy's
theorem on rectangles gives the dependence of the `n`-th coefficient on the real part `x`. It is
proportional to `exp (2 * π * n * x / a)`. This is unbounded unless `n = 0`, so only the constant
term of the series is nonzero.

## ii. Key results

- `Complex.integral_exp_mul_vertical_eq` : the integral of `exp (2 * π * n * z / a) * f z` over a
  vertical segment of the strip does not depend on the segment.
- `Complex.integral_exp_mul_vertical_eq_zero` : this integral vanishes for `n ≠ 0` if `f` is
  bounded.
- `Complex.apply_ofReal_eq_of_isBounded_strip` : a bounded analytic function on the strip with
  equal values on the two edges is constant on the real axis.

## iii. Table of contents

- A. Integrals over vertical segments
- B. Liouville's theorem on a strip

## iv. References

* Wikipedia contributors, Liouville's theorem (complex analysis), introduction (the theorem on the
  whole complex plane). <https://en.wikipedia.org/wiki/Liouville%27s_theorem_(complex_analysis)>.
  [ref: wikipedia_liouville_theorem_complex_analysis]
-/

@[expose] public section

namespace Complex

open Set
open scoped Real

variable {f : ℂ → ℂ} {a : ℝ}

/-! ## A. Integrals over vertical segments -/

/-- Let `f` be analytic on the strip `0 < Im z < a`, continuous on its closure and equal on its two
edges. Then the integral of `exp (2 * π * n * z / a) * f z` over a vertical segment of the strip is
the same for the segments with real parts `s` and `t`. -/
lemma integral_exp_mul_vertical_eq (ha : 0 < a) (hd : DifferentiableOn ℂ f (im ⁻¹' Ioo 0 a))
    (hc : ContinuousOn f (im ⁻¹' Icc 0 a)) (hf : ∀ x : ℝ, f (x + a * I) = f x) (n : ℤ) (s t : ℝ) :
    ∫ y in (0 : ℝ)..a, exp (2 * π * n * (s + y * I) / a) * f (s + y * I) =
      ∫ y in (0 : ℝ)..a, exp (2 * π * n * (t + y * I) / a) * f (t + y * I) := by
  have hexp : Differentiable ℂ fun z : ℂ => exp (2 * π * n * z / a) := by fun_prop
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (fun z => exp (2 * π * n * z / a) * f z) t (s + a * I)
    (hexp.continuous.continuousOn.mul (hc.mono fun z hz => by
      simpa [uIcc_of_le ha.le] using hz.2))
    (hexp.differentiableOn.mul (hd.mono fun z hz => by simpa [ha.le] using hz.2))
  have hper (x : ℝ) : exp (2 * π * n * (x + a * I) / a) = exp (2 * π * n * x / a) := by
    rw [← exp_periodic.int_mul n (2 * π * n * x / a)]
    congr 1
    field_simp [ofReal_ne_zero.mpr ha.ne']
  simp only [ofReal_im, ofReal_re, ofReal_zero, zero_mul, add_zero, add_im, mul_im, I_im, mul_one,
    I_re, mul_zero, zero_add, add_re, mul_re, sub_self, hper, hf, ← mul_sub,
    smul_eq_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left I_ne_zero)

/-- Let `f` be bounded and continuous on the strip `0 ≤ Im z ≤ a`, analytic inside it and equal on
its two edges. Then the integral of `exp (2 * π * n * z / a) * f z` over a vertical segment of the
strip vanishes for every nonzero integer `n`. -/
lemma integral_exp_mul_vertical_eq_zero (ha : 0 < a)
    (hd : DifferentiableOn ℂ f (im ⁻¹' Ioo 0 a)) (hc : ContinuousOn f (im ⁻¹' Icc 0 a))
    (hb : Bornology.IsBounded (f '' (im ⁻¹' Icc 0 a))) (hf : ∀ x : ℝ, f (x + a * I) = f x)
    {n : ℤ} (hn : n ≠ 0) (s : ℝ) :
    ∫ y in (0 : ℝ)..a, exp (2 * π * n * (s + y * I) / a) * f (s + y * I) = 0 := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbound (x : ℝ) : ‖∫ y in (0 : ℝ)..a, exp (2 * π * n * (x + y * I) / a) * f (x + y * I)‖ ≤
      Real.exp (2 * π * n * x / a) * M * a := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_).trans_eq
      (by rw [sub_zero, abs_of_pos ha])
    have hy' : y ∈ Icc 0 a := Ioc_subset_Icc_self (by rwa [uIoc_of_le ha.le] at hy)
    rw [norm_mul, norm_exp]
    refine mul_le_mul (le_of_eq ?_) (hM _ ⟨_, by simpa using hy', rfl⟩) (norm_nonneg _)
      (Real.exp_nonneg _)
    simp [div_ofReal_re, mul_re]
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  refine norm_le_zero_iff.mp (ge_of_tendsto' (x := Filter.atTop)
    (f := fun r : ℝ => Real.exp (-r) * M * a) ?_ fun r => ?_)
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M).mul_const a
  · have h := hbound (-r * a / (2 * π * n))
    rw [integral_exp_mul_vertical_eq ha hd hc hf n _ s] at h
    convert h using 4
    field_simp

/-! ## B. Liouville's theorem on a strip -/

/-- A bounded continuous function on the strip `0 ≤ Im z ≤ a` that is analytic inside the strip and
has equal values on its two edges is constant on the real axis. -/
lemma apply_ofReal_eq_of_isBounded_strip (ha : 0 < a) (hd : DifferentiableOn ℂ f (im ⁻¹' Ioo 0 a))
    (hc : ContinuousOn f (im ⁻¹' Icc 0 a)) (hb : Bornology.IsBounded (f '' (im ⁻¹' Icc 0 a)))
    (hf : ∀ x : ℝ, f (x + a * I) = f x) (s t : ℝ) : f s = f t := by
  have : Fact (0 < a) := ⟨ha⟩
  let V (n : ℤ) (x : ℝ) : ℂ :=
    ∫ y in (0 : ℝ)..a, exp (2 * π * n * (x + y * I) / a) * f (x + y * I)
  have hcoeff (x : ℝ) (n : ℤ) :
      AddCircle.fourierCoeff (AddCircle.liftIco a 0 fun y : ℝ => f (x + y * I)) n =
        (1 / a : ℝ) • (exp (2 * π * n * x / a) * V (-n) x) := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le ha.le fun y hy => ?_
    simp only [AddCircle.liftIco_zero_coe_apply (Ioo_subset_Ico_self hy),
      AddCircle.fourier_coe_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have hval (x : ℝ) : f x = (1 / a : ℝ) • V 0 x := by
    let g : C(AddCircle a, ℂ) := ⟨AddCircle.liftIco a 0 fun y : ℝ => f (x + y * I),
      AddCircle.liftIco_zero_continuous (by simp [hf]) (hc.comp (by fun_prop) fun y hy => by
        simpa using hy)⟩
    have hz (n : ℤ) (hn : n ≠ 0) : AddCircle.fourierCoeff g n = 0 := by
      rw [ContinuousMap.coe_mk, hcoeff, show V (-n) x = 0 from
        integral_exp_mul_vertical_eq_zero ha hd hc hb hf (neg_ne_zero.mpr hn) x,
        mul_zero, smul_zero]
    have hs := AddCircle.hasSum_fourier_series_apply_of_summable
      (summable_of_ne_finset_zero (s := {0}) fun n hn => hz n (by simpa using hn)) (0 : ℝ)
    have h := hs.unique (hasSum_single 0 fun n hn => by rw [hz n hn, zero_smul])
    rw [ContinuousMap.coe_mk, hcoeff, AddCircle.liftIco_zero_coe_apply (by simpa using ha)] at h
    simpa using h
  rw [hval, hval, show V 0 s = V 0 t from integral_exp_mul_vertical_eq ha hd hc hf 0 _ _]

end Complex
