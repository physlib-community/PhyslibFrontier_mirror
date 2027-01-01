/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.KinkFluctuation.Basic
/-!

# The internal mode of the φ⁴ kink

## i. Overview

Besides moving, the kink can vibrate about its shape. Let `m` be the mass of small oscillations
about a vacuum and `y = m (x - x₀) / 2`. The vibration has the profile `tanh y / cosh y`. It is an
eigenfunction of the fluctuation operator with eigenvalue `ω² = 3 m² / 4`, where `ω` is the angular
frequency of the vibration.

## ii. Key results

- `ScalarField.PhiFour.kinkInternalMode` : the internal mode.
- `ScalarField.PhiFour.kinkInternalMode_ne_zero` : it is not zero.
- `ScalarField.PhiFour.kinkFluctuationOperator_kinkInternalMode` : its eigenvalue.

## iii. Table of contents

- A. The internal mode

## iv. References

* J. Evslin, The φ⁴ Kink Mass at Two Loops,
  [Eqs. (3.3)–(3.5)](https://arxiv.org/pdf/2104.07991#page=8), where the internal mode is called the
  shape mode and `β = m / 2`. [ref: evslin_2021_kink]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Real

variable (P : PhiFour) (x₀ : ℝ)

/-!

## A. The internal mode

-/

/-- The internal vibrational mode `tanh y / cosh y` of the φ⁴ kink at the position `x`, with
`y = m (x - x₀) / 2`, where `m` is the mass of small oscillations about either vacuum and `x₀` the
center of the kink (cf. Evslin, Eq. (3.4) [ref: evslin_2021_kink], with a different normalization
and phase). -/
def kinkInternalMode (x : ℝ) : ℝ :=
  tanh (P.mass / 2 * (x - x₀)) / cosh (P.mass / 2 * (x - x₀))

lemma kinkInternalMode_apply (x : ℝ) : P.kinkInternalMode x₀ x =
    tanh (P.mass / 2 * (x - x₀)) / cosh (P.mass / 2 * (x - x₀)) := rfl

lemma contDiff_kinkInternalMode {n : ℕ} : ContDiff ℝ n (P.kinkInternalMode x₀) :=
  (contDiff_tanh.comp (by fun_prop)).div (contDiff_cosh.comp (by fun_prop))
    fun _ => (cosh_pos _).ne'

lemma kinkInternalMode_ne_zero : P.kinkInternalMode x₀ ≠ 0 := fun h => by
  have h1 := congrFun h (x₀ + 2 / P.mass)
  have h2 : P.mass / 2 * (x₀ + 2 / P.mass - x₀) = 1 := by
    have := P.mass_pos.ne'
    field_simp
    ring
  rw [kinkInternalMode, h2, Pi.zero_apply, tanh_eq_sinh_div_cosh] at h1
  exact (div_pos (div_pos (sinh_pos_iff.mpr one_pos) (cosh_pos 1)) (cosh_pos 1)).ne' h1

lemma hasDerivAt_kinkInternalMode (x : ℝ) : HasDerivAt (P.kinkInternalMode x₀)
    (P.mass / 2 * ((1 - 2 * tanh (P.mass / 2 * (x - x₀)) ^ 2) / cosh (P.mass / 2 * (x - x₀))))
    x := by
  have hy := ((hasDerivAt_id' x).sub_const x₀).const_mul (P.mass / 2)
  have hc := (cosh_pos (P.mass / 2 * (x - x₀))).ne'
  convert ((hasDerivAt_tanh _).comp x hy).div ((hasDerivAt_cosh _).comp x hy) hc using 1
  · rfl
  simp only [Function.comp_apply, sinh_eq_tanh_mul_cosh]
  field_simp
  ring

/-- The internal mode of the φ⁴ kink oscillates with squared angular frequency `3 m² / 4`, where `m`
is the mass of small oscillations about either vacuum (cf. Evslin, Eq. (3.5)
[ref: evslin_2021_kink]). -/
lemma kinkFluctuationOperator_kinkInternalMode (x : ℝ) :
    P.kinkFluctuationOperator x₀ (P.kinkInternalMode x₀) x =
      3 * P.mass ^ 2 / 4 * P.kinkInternalMode x₀ x := by
  have hy := ((hasDerivAt_id' x).sub_const x₀).const_mul (P.mass / 2)
  have hc := (cosh_pos (P.mass / 2 * (x - x₀))).ne'
  have h : HasDerivAt (deriv (P.kinkInternalMode x₀)) (P.mass ^ 2 / 4 *
      ((6 * tanh (P.mass / 2 * (x - x₀)) ^ 2 - 5) * P.kinkInternalMode x₀ x)) x := by
    rw [show deriv (P.kinkInternalMode x₀) = _ from
      funext fun x => (P.hasDerivAt_kinkInternalMode x₀ x).deriv]
    convert (((((hasDerivAt_tanh _).comp x hy).pow 2).const_mul 2).const_sub 1).div
      ((hasDerivAt_cosh _).comp x hy) hc |>.const_mul (P.mass / 2) using 1
    · rfl
    simp only [kinkInternalMode, Function.comp_apply, Pi.pow_apply, sinh_eq_tanh_mul_cosh,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  rw [kinkFluctuationOperator_eq_tanh, h.deriv]
  ring

end ScalarField.PhiFour
