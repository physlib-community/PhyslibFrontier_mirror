/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.KaluzaKleinCircle.Momentum

/-!
# Fourier modes on the Kaluza–Klein circle

## i. Overview

The Fourier waves on the circle lift to periodic plane waves on the real line.
In natural units the momentum operator acts by minus i times the spatial derivative.

## ii. Key results

- `KaluzaKleinCircle.momentum_mul_mode` : the momentum eigenvalue of each wave.

## iii. Table of contents

- A. Fourier modes on the Kaluza–Klein circle

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open ComplexConjugate
open Complex (I)

/-!
## A. Fourier modes on the Kaluza–Klein circle
-/

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-- The normalized Fourier wave on the covering line of the circle, with unit
amplitude at the origin. -/
def mode (n : ℤ) (y : ℝ) : ℂ := AddCircle.fourier n (y : AddCircle K.period)

@[simp]
lemma norm_mode (n : ℤ) (y : ℝ) : ‖K.mode n y‖ = 1 :=
  Circle.norm_coe _

lemma mode_eq (n : ℤ) (y : ℝ) :
    K.mode n y = Complex.exp (I * K.momentum n * y) := by
  rw [mode, AddCircle.fourier_coe_apply]
  congr 1
  have hp : (K.period : ℂ) ≠ 0 := by exact_mod_cast K.period_pos.ne'
  apply (div_eq_iff hp).mpr
  have h := congrArg Complex.ofReal (K.momentum_mul_period n)
  push_cast at h
  linear_combination -I * (y : ℂ) * h

lemma periodic_mode (n : ℤ) : Function.Periodic (K.mode n) K.period := by
  simp_rw [funext (K.mode_eq n)]
  exact (K.periodic_iff_exists_momentum _).mpr ⟨n, rfl⟩

@[simp]
lemma mode_zero (y : ℝ) : K.mode 0 y = 1 := by simp [mode_eq]

lemma mode_neg (n : ℤ) (y : ℝ) : K.mode (-n) y = conj (K.mode n y) :=
  AddCircle.fourier_neg

lemma hasDerivAt_mode (n : ℤ) (y : ℝ) :
    HasDerivAt (K.mode n) (I * K.momentum n * K.mode n y) y := by
  rw [funext (K.mode_eq n)]
  refine (?_ : HasDerivAt (fun z : ℂ => Complex.exp (I * K.momentum n * z)) _ _).comp_ofReal
  simpa [mul_comm] using (hasDerivAt_mul_const (I * K.momentum n) (x := (y : ℂ))).cexp

/-- Each Fourier wave is an eigenfunction of the momentum operator on the circle. -/
lemma momentum_mul_mode (n : ℤ) (y : ℝ) :
    (K.momentum n : ℂ) * K.mode n y = -I * deriv (K.mode n) y := by
  rw [(K.hasDerivAt_mode n y).deriv, ← mul_assoc, ← mul_assoc]
  simp

end KaluzaKleinCircle
