/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
/-!

# Schwarzschild–anti-de Sitter black holes

## i. Overview

A static, uncharged black hole in four-dimensional anti-de Sitter space has metric function
`f(r) = 1 − 2GM/r + r²/L²`. Here `G` is Newton's constant, `L` is the anti-de Sitter radius and
`M` is the black hole mass. We use natural units `c = ħ = k_B = 1`.

## ii. Key results

- `SchwarzschildAdSConstants` : Newton's constant and the anti-de Sitter radius.
- `SchwarzschildAdSConstants.metricFunction` : the metric function.
- `SchwarzschildAdSConstants.existsUnique_pos_metricFunction_eq_zero` : one horizon.

## iii. Table of contents

- A. Constants
- B. Metric function

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (15) and the metric function below it, in four
  dimensions with `G = 1`,
  https://arxiv.org/html/2009.00291v4#S3.E15. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

/-!

## A. Constants

-/

/-- The constants shared by four-dimensional Schwarzschild–anti-de Sitter black holes, in
natural units. -/
structure SchwarzschildAdSConstants where
  /-- Newton's gravitational constant. -/
  gravitationalConstant : ℝ
  /-- Newton's gravitational constant is positive. -/
  gravitationalConstant_pos : 0 < gravitationalConstant
  /-- The anti-de Sitter radius. -/
  adsRadius : ℝ
  /-- The anti-de Sitter radius is positive. -/
  adsRadius_pos : 0 < adsRadius

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

lemma adsRadius_div_sqrt_three_lt_adsRadius : B.adsRadius / √3 < B.adsRadius :=
  div_lt_self B.adsRadius_pos (by rw [Real.lt_sqrt zero_le_one]; norm_num)

/-!

## B. Metric function

-/

/-- The metric function of a Schwarzschild–anti-de Sitter black hole of mass `M` at areal
radius `r`. -/
noncomputable def metricFunction (M r : ℝ) : ℝ :=
  1 - 2 * B.gravitationalConstant * M / r + r ^ 2 / B.adsRadius ^ 2

lemma metricFunction_def (M r : ℝ) : B.metricFunction M r =
    1 - 2 * B.gravitationalConstant * M / r + r ^ 2 / B.adsRadius ^ 2 := rfl

lemma hasDerivAt_metricFunction (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (B.metricFunction M)
      (2 * B.gravitationalConstant * M / r ^ 2 + 2 * r / B.adsRadius ^ 2) r := by
  refine ((((hasDerivAt_inv hr).const_mul (2 * B.gravitationalConstant * M)).const_sub 1).add
    ((hasDerivAt_pow 2 r).div_const (B.adsRadius ^ 2))).congr_deriv ?_
  simp [div_eq_mul_inv]

/-- A Schwarzschild–anti-de Sitter black hole of positive mass has exactly one horizon. -/
lemma existsUnique_pos_metricFunction_eq_zero {M : ℝ} (hM : 0 < M) :
    ∃! r, 0 < r ∧ B.metricFunction M r = 0 := by
  have hG := B.gravitationalConstant_pos
  have hL := B.adsRadius_pos
  set p : ℝ → ℝ := fun r => r + r ^ 3 / B.adsRadius ^ 2 - 2 * B.gravitationalConstant * M with hp
  have hf : ∀ r, 0 < r → (B.metricFunction M r = 0 ↔ p r = 0) := by
    intro r hr
    have h : B.metricFunction M r = p r / r := by
      rw [metricFunction_def, hp]
      field_simp
      ring
    rw [h, div_eq_zero_iff, or_iff_left hr.ne']
  have hmono : StrictMono p := fun a b hab => by
    have h3 : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide) hab
    have := div_lt_div_of_pos_right h3 (by positivity : 0 < B.adsRadius ^ 2)
    simp only [hp]
    linarith
  have hcont : Continuous p := by fun_prop
  have hzero : p 0 < 0 := by simp [hp]; positivity
  have hend : 0 ≤ p (2 * B.gravitationalConstant * M) := by
    simp only [hp]
    have : 0 ≤ (2 * B.gravitationalConstant * M) ^ 3 / B.adsRadius ^ 2 := by positivity
    linarith
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by positivity) hcont.continuousOn
    ⟨hzero.le, hend⟩
  have hrpos : 0 < r := hr.1.lt_of_ne fun h => hzero.ne (by rwa [← h] at hr0)
  exact ⟨r, ⟨hrpos, (hf r hrpos).2 hr0⟩, fun s hs => hmono.injective (by
    rw [(hf s hs.1).1 hs.2, hr0])⟩

end SchwarzschildAdSConstants
