/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
/-!

# Schwartz functions: inner products and rapid decay

## i. Overview

A Schwartz function is square-integrable, so it defines an element of `L²`. Its inner product with
any other element of `L²` is the integral of the pointwise inner products. Mathlib's
`SchwartzMap.inner_toL2_toL2_eq` states this for two Schwartz functions with complex values. Here
only one of the two is a Schwartz function, and the values can be real or complex.

A smooth function is Schwartz if all derivatives of its polynomially weighted versions are
uniformly bounded. It suffices to use powers of one plus the squared radius.

## ii. Key results

- `SchwartzMap.inner_toL2_eq_integral_inner` : the inner product of a Schwartz function with an
  element of `L²` is an integral.
- `SchwartzMap.exists_eq_of_bounded_iteratedFDeriv_one_add_norm_sq_pow_smul` : a criterion for
  rapid decay of all derivatives.

## iii. Table of contents

- A. The inner product with an element of `L²`
- B. Rapid decay from weighted derivative bounds

## iv. References

* Wikipedia, Lp space, section Special cases (the inner product of `L²` as an integral).
  <https://en.wikipedia.org/wiki/Lp_space#Special_cases>. [ref: wikipedia_lp_space]

-/

@[expose] public section

namespace SchwartzMap

open MeasureTheory
open scoped SchwartzMap

/-!

## A. The inner product with an element of `L²`

-/

/-- The inner product in `L²` of a Schwartz function `f` and a square-integrable function `g` is the
integral of the inner products of their values. -/
lemma inner_toL2_eq_integral_inner {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [InnerProductSpace 𝕜 F]
    {μ : Measure E} [μ.HasTemperateGrowth] (f : 𝓢(E, F)) (g : Lp F 2 μ) :
    inner 𝕜 (f.toLp 2 μ) g = ∫ x, inner 𝕜 (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero μ] with x hx
  rw [hx]

/-!

## B. Rapid decay from weighted derivative bounds

-/

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

private lemma exists_bound_sub_const_smul (hf : ContDiff ℝ ∞ f) (n : ℕ) (hn : n ≠ 0)
    (ih : ∀ j < n, ∀ m : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖x‖ ^ 2) ^ m *
      ‖iteratedFDeriv ℝ j f x‖ ≤ C) {w : E → ℝ} (hw : w.HasTemperateGrowth) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fun y => (w y - w x) • f y) x‖ ≤ C := by
  have term (i : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (fun y => w y - w x) x‖ *
      ‖iteratedFDeriv ℝ (n - i) f x‖ ≤ C := by
    by_cases hi : i = 0
    · exact ⟨0, fun x => by rw [hi, norm_iteratedFDeriv_zero]; simp⟩
    obtain ⟨k, A, hA, h⟩ := hw.norm_iteratedFDeriv_le_uniform i
    obtain ⟨B, hB⟩ := ih (n - i) (by omega) k
    refine ⟨A * 2 ^ k * B, fun x => ?_⟩
    rw [iteratedFDeriv_sub_const_apply (by omega : 1 ≤ i)]
    have hx : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have hle := (h i le_rfl x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hx k) hA)
    rw [mul_pow, ← mul_assoc] at hle
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB x) (by positivity))
  choose C hC using term
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i, fun x => ?_⟩
  refine (norm_iteratedFDeriv_smul_le (hw.1.sub contDiff_const) hf x (mod_cast le_top)).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i x) (by positivity)

/-- A smooth function is Schwartz if multiplying by any natural power of one plus the squared
radius gives a function with bounded derivatives of every order, including order zero. -/
lemma exists_eq_of_bounded_iteratedFDeriv_one_add_norm_sq_pow_smul (hf : ContDiff ℝ ∞ f)
    (hb : ∀ m n : ℕ, ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (1 + ‖y‖ ^ 2) ^ m • f y) x‖ ≤ C) :
    ∃ g : 𝓢(E, F), ⇑g = f := by
  have bound (n : ℕ) : ∀ m : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖x‖ ^ 2) ^ m *
      ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m
      obtain ⟨A, hA⟩ := hb m n
      by_cases hn : n = 0
      · subst n
        refine ⟨A, fun x => ?_⟩
        specialize hA x
        rwa [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (by positivity),
          ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f)] at hA
      let w := fun y : E => (1 + ‖y‖ ^ 2) ^ m
      have hw : w.HasTemperateGrowth :=
        ((Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq E)).pow m
      obtain ⟨B, hB⟩ := exists_bound_sub_const_smul hf n hn ih hw
      refine ⟨A + B, fun x => ?_⟩
      have he : (fun y => (w y - w x) • f y) = (fun y => w y • f y) - w x • f := by
        ext y
        simp [sub_smul]
      have hd : ContDiff ℝ n f := hf.of_le (mod_cast le_top)
      specialize hB x
      rw [he, iteratedFDeriv_sub (f := fun y => w y • f y) (g := w x • f)
        ((hw.1.of_le (mod_cast le_top)).smul hd)
        (hd.const_smul (w x)), Pi.sub_apply, iteratedFDeriv_const_smul_apply hd.contDiffAt] at hB
      have h := (norm_sub_le _ _).trans (add_le_add (hA x) hB)
      rw [sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg (show 0 ≤ w x by dsimp [w]; positivity)] at h
      exact h
  refine ⟨⟨f, hf, fun k n => ?_⟩, rfl⟩
  obtain ⟨C, hC⟩ := bound n k
  exact ⟨C, fun x => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x)
    (by nlinarith [sq_nonneg (‖x‖ - 1)]) k) (norm_nonneg _)).trans (hC x)⟩

end SchwartzMap
