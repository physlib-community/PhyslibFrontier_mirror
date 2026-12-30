/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.RindlerFrame.Worldline
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-!

# Unruh modes across the Rindler horizon

## i. Overview

For a massless scalar in one space dimension consider the sector depending on advanced
Minkowski time `V = t + x`. We use the lower half-plane prescription for positive
Minkowski frequency. We do not prove the Fourier characterization of that prescription.
Rotating the logarithm's cut onto the positive imaginary axis gives one holomorphic
function through both real half-axes. Its restrictions are a right Rindler wave and a
conjugate left Rindler wave with a smaller amplitude at positive Rindler frequency.
We omit the common plane-wave
normalization and choose the right amplitude to be one.

## ii. Key results

- `RindlerFrame.unruhMode_worldline_zero` : the proper-time frequency at the origin.
- `RindlerFrame.unruhMode_neg` : the relative amplitude across the horizon.

## iii. Table of contents

- A. Lower half-plane continuation
- B. Restriction to the two wedges
- C. Wedge mixing

## iv. References

* L. C. B. Crispino, A. Higuchi and G. E. A. Matsas, The Unruh effect and its applications,
  [equations (2.61)–(2.64)](https://arxiv.org/pdf/0710.5373#page=8). [ref: crispino2008_unruh]

-/

@[expose] public noncomputable section

namespace RindlerFrame

open Complex Real

variable (R : RindlerFrame)
local notation "a" => R.accelerationScale

/-!
## A. Lower half-plane continuation
-/

/-- The Unruh mode of Rindler angular frequency `ω` as a function of complex advanced
Minkowski time, with unit right-wedge amplitude. The horizon is excluded. -/
def unruhMode (ω : ℝ) (z : ℂ) : ℂ :=
  cexp (-I * (ω / a : ℝ) * (Complex.log (I * (a * z)) - π / 2 * I))

/-- The Unruh mode is holomorphic below the real axis and across both real half-axes. -/
lemma differentiableAt_unruhMode (ω : ℝ) {z : ℂ} (hz : z.im < 0 ∨ z.re ≠ 0) :
    DifferentiableAt ℂ (R.unruhMode ω) z := by
  have ha := R.accelerationScale_pos
  have h : I * (a * z) ∈ slitPlane := by
    simp only [slitPlane, Set.mem_ofPred_eq, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add]
    rcases hz with h | h
    · exact Or.inl (neg_pos.mpr (mul_neg_of_pos_of_neg ha h))
    · exact Or.inr (mul_ne_zero ha.ne' h)
  have hd : DifferentiableAt ℂ (fun w : ℂ => I * (a * w)) z := by fun_prop
  exact (((hd.clog h).sub_const (π / 2 * I)).const_mul (-I * (ω / a : ℝ))).cexp

/-!
## B. Restriction to the two wedges
-/

/-- The right-wedge restriction of the Unruh mode has logarithmic phase in advanced
Minkowski time. -/
lemma unruhMode_pos (ω : ℝ) {V : ℝ} (hV : 0 < V) :
    R.unruhMode ω V = cexp (-I * (ω / a : ℝ) * Real.log (a * V)) := by
  rw [unruhMode, ← ofReal_mul, log_mul_ofReal _ (mul_pos R.accelerationScale_pos hV) _ I_ne_zero,
    log_I, add_sub_cancel_right]

/-- In right Rindler coordinates the Unruh mode is a plane wave. -/
lemma unruhMode_toMinkowski (ω : ℝ) (q : ℝ × ℝ) :
    R.unruhMode ω ((R.toMinkowski q).2 + (R.toMinkowski q).1 : ℝ) =
      cexp (-I * ω * (q.2 + q.1 : ℝ)) := by
  have ha := R.accelerationScale_pos
  rw [R.snd_add_fst_toMinkowski, R.unruhMode_pos ω (div_pos (Real.exp_pos _) ha),
    mul_div_cancel₀ _ ha.ne', Real.log_exp, mul_assoc (-I), ← ofReal_mul,
    ← mul_assoc, div_mul_cancel₀ _ ha.ne', ofReal_mul, mul_assoc]

/-- At the Rindler origin the Unruh mode frequency is measured in proper time. -/
lemma unruhMode_worldline_zero (ω τ : ℝ) :
    R.unruhMode ω ((R.worldline 0 τ).2 + (R.worldline 0 τ).1 : ℝ) = cexp (-I * ω * τ) := by
  rw [R.worldline_zero, R.unruhMode_toMinkowski, zero_add]

/-- At positive Rindler frequency the left restriction of the Unruh mode is suppressed
relative to the reflected right wave. -/
lemma unruhMode_neg (ω : ℝ) {V : ℝ} (hV : 0 < V) :
    R.unruhMode ω (-V) = Real.exp (-(π * ω / a)) * R.unruhMode ω V := by
  rw [R.unruhMode_pos ω hV, unruhMode, mul_neg, mul_neg, ← neg_mul, ← ofReal_mul,
    log_mul_ofReal _ (mul_pos R.accelerationScale_pos hV) _ (neg_ne_zero.mpr I_ne_zero),
    log_neg_I, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (π * (ω : ℂ) / a) * I_sq

/-- In future-directed left Rindler advanced time the Unruh mode has negative
frequency for positive right frequency. -/
lemma unruhMode_left (ω v : ℝ) :
    R.unruhMode ω (-(Real.exp (a * -v) / a : ℝ)) =
      Real.exp (-(π * ω / a)) * cexp (I * ω * v) := by
  rw [R.unruhMode_neg ω (div_pos (Real.exp_pos _) R.accelerationScale_pos),
    ← show (R.toMinkowski (-v, 0)).2 + (R.toMinkowski (-v, 0)).1 =
      Real.exp (a * -v) / a by rw [R.snd_add_fst_toMinkowski, zero_add],
    R.unruhMode_toMinkowski, zero_add, ofReal_neg,
    neg_mul, neg_mul_neg]

/-!
## C. Wedge mixing
-/

/-- Relative amplitude of the Unruh mode’s conjugate partner in the opposite wedge, sampled at
left advanced Rindler time zero. -/
def partnerAmplitude (ω : ℝ) : ℝ := ‖R.unruhMode ω (-(1 / a : ℝ))‖

lemma partnerAmplitude_eq (ω : ℝ) :
    R.partnerAmplitude ω = Real.exp (-(π * ω / a)) := by
  have h := R.unruhMode_left ω 0
  simp only [neg_zero, mul_zero, Real.exp_zero, ofReal_zero, Complex.exp_zero, mul_one] at h
  rw [partnerAmplitude, h, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma partnerAmplitude_pos (ω : ℝ) : 0 < R.partnerAmplitude ω := by
  rw [R.partnerAmplitude_eq]
  exact Real.exp_pos _

/-- The Unruh mode’s conjugate partner has smaller amplitude at positive frequency. -/
lemma partnerAmplitude_lt_one {ω : ℝ} (hω : 0 < ω) : R.partnerAmplitude ω < 1 := by
  rw [R.partnerAmplitude_eq, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (div_pos (mul_pos Real.pi_pos hω) R.accelerationScale_pos)

lemma partnerAmplitude_sq_lt_one (hω : 0 < ω) : R.partnerAmplitude ω ^ 2 < 1 := by
  have h := R.partnerAmplitude_lt_one hω
  nlinarith [R.partnerAmplitude_pos ω]

/-- Subtracting the reflected Unruh mode with the partner amplitude cancels the left wave. -/
lemma unruhMode_neg_sub_partnerAmplitude_mul_unruhMode (ω : ℝ) {V : ℝ} (hV : 0 < V) :
    R.unruhMode ω (-V) - R.partnerAmplitude ω * R.unruhMode ω V = 0 := by
  rw [R.partnerAmplitude_eq, R.unruhMode_neg ω hV, sub_self]

/-- Subtracting the reflected Unruh mode weighted by the left partner amplitude leaves
the right plane wave multiplied by the squared right-wave amplitude minus the squared
left partner amplitude. -/
lemma unruhMode_sub_partnerAmplitude_mul_unruhMode_neg (ω : ℝ) {V : ℝ} (hV : 0 < V) :
    R.unruhMode ω V - R.partnerAmplitude ω * R.unruhMode ω (-V) =
      (1 - (R.partnerAmplitude ω : ℂ) ^ 2) * R.unruhMode ω V := by
  rw [R.unruhMode_neg ω hV, ← R.partnerAmplitude_eq]
  ring

end RindlerFrame
