/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.KaluzaKleinCircle.Mode

/-!
# The Kaluza–Klein mass tower

## i. Overview

In the five-dimensional wave equation the second derivative along the circle adds
to the four-dimensional wave operator. On a Fourier mode this derivative contributes
minus the momentum squared, just like a four-dimensional mass term. We consider a
flat product metric with no gauge field and a fixed radius.

## ii. Key results

- `KaluzaKleinCircle.mass_eq` : the mass spectrum of a massless five-dimensional scalar.
- `KaluzaKleinCircle.deriv_deriv_mode` : the mass term from the compact dimension.

## iii. Table of contents

- A. The Kaluza–Klein mass tower

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open Complex (I)

/-!
## A. The Kaluza–Klein mass tower
-/

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-- The four-dimensional mass induced by compact momentum for a massless
five-dimensional scalar. -/
def mass (n : ℤ) : ℝ := |K.momentum n|

/-- The Kaluza–Klein mass of a massless five-dimensional scalar is the absolute
mode number divided by the compactification radius. -/
lemma mass_eq (n : ℤ) : K.mass n = |(n : ℝ)| / K.radius := by
  rw [mass, momentum, abs_div, abs_of_pos K.radius_pos]

lemma mass_nonneg (n : ℤ) : 0 ≤ K.mass n := abs_nonneg _

/-- The Kaluza–Klein zero mode of a massless five-dimensional scalar is massless. -/
@[simp]
lemma mass_zero : K.mass 0 = 0 := by simp [mass]

/-- Only the zero mode of a massless five-dimensional scalar remains massless
after circle compactification. -/
@[simp]
lemma mass_eq_zero_iff (n : ℤ) : K.mass n = 0 ↔ n = 0 := by
  simp [mass_eq, div_eq_zero_iff, K.radius_pos.ne']

/-- Opposite compact momenta give the same Kaluza–Klein mass for a massless scalar. -/
@[simp]
lemma mass_neg (n : ℤ) : K.mass (-n) = K.mass n := by simp [mass]

/-- Two Kaluza–Klein modes of a massless scalar on a circle have equal mass
precisely when their indices agree up to sign. -/
lemma mass_eq_mass_iff (m n : ℤ) : K.mass m = K.mass n ↔ m = n ∨ m = -n := by
  rw [mass_eq, mass_eq, div_left_inj₀ K.radius_pos.ne', abs_eq_abs]
  norm_cast

/-- Successive nonnegative mode numbers give equally spaced Kaluza–Klein masses
for a massless five-dimensional scalar on a circle. -/
lemma mass_succ (n : ℕ) : K.mass (n + 1) = K.mass n + 1 / K.radius := by
  simp [mass_eq, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), add_div]

lemma mass_sq (n : ℤ) : K.mass n ^ 2 = K.momentum n ^ 2 := sq_abs _

/-- On each Fourier mode, the second derivative along the circle produces the
negative mass squared term of the four-dimensional Klein–Gordon equation. -/
lemma deriv_deriv_mode (n : ℤ) (y : ℝ) :
    deriv (deriv (K.mode n)) y = -(K.mass n : ℂ) ^ 2 * K.mode n y := by
  have h : deriv (K.mode n) = fun z => I * K.momentum n * K.mode n z :=
    funext fun z => (K.hasDerivAt_mode n z).deriv
  rw [h, ((K.hasDerivAt_mode n y).const_mul (I * K.momentum n)).deriv,
    ← Complex.ofReal_pow, mass_sq, Complex.ofReal_pow]
  linear_combination (K.momentum n : ℂ) ^ 2 * K.mode n y * Complex.I_sq

end KaluzaKleinCircle
