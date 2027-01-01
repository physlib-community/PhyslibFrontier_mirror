/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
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
- `Complex.apply_eq_of_periodic_of_isBounded_strip` : an entire function with an imaginary period
  that is bounded on one period strip is constant.
- `Complex.eq_zero_of_half_shift_eq_neg` : an entire function bounded on a strip, whose values at
  `t + a * I / 2` and `t - a * I / 2` are opposite for real `t`, vanishes.

## iii. Table of contents

- A. Integrals over vertical segments
- B. Liouville's theorem on a strip
- C. Entire functions with an imaginary period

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

/-! ## C. Entire functions with an imaginary period -/

/-- An entire function with period `a * I` that is bounded on the strip `0 ≤ Im z ≤ a` is
constant. -/
lemma apply_eq_of_periodic_of_isBounded_strip (ha : a ≠ 0) (hd : Differentiable ℂ f)
    (hp : Function.Periodic f (a * I)) (hb : Bornology.IsBounded (f '' (im ⁻¹' uIcc 0 a)))
    (z w : ℂ) : f z = f w := by
  refine hd.apply_eq_apply_of_bounded (hb.subset ?_) z w
  rintro _ ⟨u, rfl⟩
  refine ⟨u - ⌊u.im / a⌋ * (a * I), ?_, hp.sub_int_mul_eq _⟩
  have he : (u - ⌊u.im / a⌋ * (a * I)).im = Int.fract (u.im / a) * a := by
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ ha]
    simp
  rw [mem_preimage, he, ← segment_eq_uIcc, segment_eq_image]
  exact ⟨Int.fract (u.im / a), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by simp⟩

/-- An entire function vanishes if its values at `t + a * I / 2` and `t - a * I / 2` are
opposite for every real `t`, and it is bounded on the strip `0 ≤ Im z ≤ 2 * a`. -/
lemma eq_zero_of_half_shift_eq_neg (hd : Differentiable ℂ f)
    (hb : Bornology.IsBounded (f '' (im ⁻¹' uIcc 0 (2 * a))))
    (h : ∀ t : ℝ, f (t + a * I / 2) = -f (t - a * I / 2)) : f = 0 := by
  have hreal : Filter.Tendsto ((↑) : ℝ → ℂ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht => ofReal_ne_zero.mpr ht)⟩
  have hshift : (fun z => f (z + a * I / 2)) = fun z => -f (z - a * I / 2) :=
    AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      (fun z _ => (hd.comp (differentiable_id.add_const _)).analyticAt z)
      (fun z _ => (hd.comp (differentiable_id.sub_const _)).neg.analyticAt z)
      (hreal.frequently (Filter.Frequently.of_forall h))
  have hanti : Function.Antiperiodic f (a * I) := fun z => by
    have he := congrFun hshift (z + a * I / 2)
    rwa [add_assoc, add_halves, add_sub_cancel_right] at he
  by_cases ha : a = 0
  · funext z
    have he := congrFun hshift z
    simp only [ha, ofReal_zero, zero_mul, zero_div, add_zero, sub_zero] at he
    exact (self_eq_neg.mp he : f z = 0)
  have hconst (z : ℂ) : f z = f 0 :=
    apply_eq_of_periodic_of_isBounded_strip (mul_ne_zero two_ne_zero ha) hd
      (by simpa only [ofReal_mul, ofReal_ofNat, mul_assoc] using hanti.periodic_two_mul) hb _ _
  have he := hanti 0
  rw [zero_add, hconst (a * I)] at he
  exact funext fun z => (hconst z).trans (self_eq_neg.mp he)

end Complex
