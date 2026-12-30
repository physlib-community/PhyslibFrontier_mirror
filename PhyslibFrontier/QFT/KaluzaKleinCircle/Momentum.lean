/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.KaluzaKleinCircle.Basic

/-!
# Momentum on the Kaluza–Klein circle

## i. Overview

At each point of four-dimensional spacetime the field has a profile on a circle of
fixed radius. In natural units a wave with momentum `p` along the circle has phase
`exp (I * p * y)` at distance `y` from the origin. Single-valuedness restricts `p`
to integer multiples of the inverse radius.

## ii. Key results

- `KaluzaKleinCircle.periodic_iff_exists_momentum` : quantization of momentum.

## iii. Table of contents

- A. Momentum on the Kaluza–Klein circle

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open Real
open Complex (I)

/-!
## A. Momentum on the Kaluza–Klein circle
-/

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-- The signed momentum along the extra dimension in natural units. -/
def momentum (n : ℤ) : ℝ := n / K.radius

@[simp]
lemma momentum_zero : K.momentum 0 = 0 := by simp [momentum]

@[simp]
lemma momentum_neg (n : ℤ) : K.momentum (-n) = -K.momentum n := by
  simp [momentum, neg_div]

lemma momentum_mul_period (n : ℤ) : K.momentum n * K.period = n * (2 * π) := by
  have h := K.radius_pos.ne'
  simp only [momentum, period]
  field_simp

/-- A plane wave fits on the circle exactly when its momentum is an integer multiple
of the inverse radius. -/
lemma periodic_iff_exists_momentum (p : ℝ) :
    Function.Periodic (fun y : ℝ => Complex.exp (I * p * y)) K.period ↔
      ∃ n : ℤ, p = K.momentum n := by
  constructor
  · intro h
    have he : Complex.exp (I * p * K.period) = 1 := by simpa using h 0
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    refine ⟨n, mul_right_cancel₀ K.period_pos.ne' ?_⟩
    rw [K.momentum_mul_period]
    apply Complex.ofReal_injective
    push_cast
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hn
  · rintro ⟨n, rfl⟩ y
    have he : Complex.exp (I * K.momentum n * K.period) = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨n, ?_⟩
      rw [mul_assoc, ← Complex.ofReal_mul, K.momentum_mul_period]
      push_cast
      ring
    simp only [Complex.ofReal_add, mul_add, Complex.exp_add, he, mul_one]

end KaluzaKleinCircle
