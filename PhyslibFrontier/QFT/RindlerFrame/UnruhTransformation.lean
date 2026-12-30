/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.RindlerFrame.UnruhMode
public import PhyslibFrontier.QFT.BosonicMode.BogoliubovTransformation
/-!

# Single-mode occupation at the Rindler origin

## i. Overview

The ratio of the partner amplitude to the unit right amplitude fixes the relative
magnitudes of the two Bogoliubov coefficients. We use the inverse operator convention
with positive creation coefficient, expressing the Rindler annihilator in terms of
vacuum modes. The commutation relation fixes the common normalization.

In the field transformation the creation operator acts on a distinct partner mode.
We use a single oscillator with the same coefficients to compute the mean occupation
only. This does not identify the full two-mode state with a single squeezed state.
The input vacuum represents the Minkowski vacuum under the lower half-plane prescription.

## ii. Key results

- `RindlerFrame.unruhTransformation_ratio` : the Boltzmann factor from wedge mixing.
- `RindlerFrame.inner_numberOperator_unruhTransformation` : the Planck spectrum.

## iii. Table of contents

- A. Canonical normalization
- B. Occupation in the input vacuum

## iv. References

* L. C. B. Crispino, A. Higuchi and G. E. A. Matsas, The Unruh effect and its applications,
  [equations (2.66)–(2.70)](https://arxiv.org/pdf/0710.5373#page=8). [ref: crispino2008_unruh]

-/

@[expose] public noncomputable section

namespace RindlerFrame

open QuantumMechanics Real
open scoped InnerProductSpace

variable (R : RindlerFrame) {ω : ℝ}
local notation "a" => R.accelerationScale

/-!
## A. Canonical normalization
-/

/-- The common normalization of the two Unruh amplitudes at angular frequency `ω`. -/
def unruhNormalization (ω : ℝ) : ℝ := 1 / √(1 - R.partnerAmplitude ω ^ 2)

lemma unruhNormalization_pos (hω : 0 < ω) : 0 < R.unruhNormalization ω :=
  one_div_pos.mpr (Real.sqrt_pos.2 (sub_pos.mpr (R.partnerAmplitude_sq_lt_one hω)))

/-- The squared amplitudes of the normalized Unruh mode’s right wave and conjugate left
partner differ by one as required by the bosonic commutation relation. -/
lemma unruhNormalization_sq_sub_sq (hω : 0 < ω) :
    R.unruhNormalization ω ^ 2 - (R.partnerAmplitude ω * R.unruhNormalization ω) ^ 2 = 1 := by
  have h := sub_pos.mpr (R.partnerAmplitude_sq_lt_one hω)
  rw [mul_pow, ← one_sub_mul, unruhNormalization, div_pow, Real.sq_sqrt h.le, one_pow,
    mul_div_cancel₀ _ h.ne']

/-- Single-mode Bogoliubov transformation reproducing the Unruh occupation at positive
Rindler angular frequency `ω`. -/
def unruhTransformation (hω : 0 < ω) : BogoliubovTransformation where
  annihilationCoefficient := R.unruhNormalization ω
  creationCoefficient := (R.partnerAmplitude ω * R.unruhNormalization ω : ℝ)
  norm_annihilationCoefficient_sq_sub_norm_creationCoefficient_sq_eq_one := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    exact R.unruhNormalization_sq_sub_sq hω

lemma norm_annihilationCoefficient_unruhTransformation (hω : 0 < ω) :
    ‖(R.unruhTransformation hω).annihilationCoefficient‖ = R.unruhNormalization ω := by
  simp only [unruhTransformation, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (R.unruhNormalization_pos hω)]

lemma norm_creationCoefficient_unruhTransformation (hω : 0 < ω) :
    ‖(R.unruhTransformation hω).creationCoefficient‖ =
      R.partnerAmplitude ω * R.unruhNormalization ω := by
  simp only [unruhTransformation, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (R.partnerAmplitude_pos ω) (R.unruhNormalization_pos hω))]

/-- The squared Bogoliubov coefficient ratio is the Boltzmann factor for the observer
at the Rindler origin. -/
lemma unruhTransformation_ratio (hω : 0 < ω) :
    ‖(R.unruhTransformation hω).creationCoefficient‖ ^ 2 /
      ‖(R.unruhTransformation hω).annihilationCoefficient‖ ^ 2 = exp (-(2 * π * ω / a)) := by
  rw [R.norm_creationCoefficient_unruhTransformation,
    R.norm_annihilationCoefficient_unruhTransformation,
    mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ (R.unruhNormalization_pos hω).ne'),
    R.partnerAmplitude_eq, sq, ← Real.exp_add]
  congr 1
  ring

/-!
## B. Occupation in the input vacuum
-/

/-- The single-mode vacuum occupation at the Rindler origin has a Planck spectrum
set by the observer's proper acceleration. -/
lemma inner_numberOperator_unruhTransformation {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] {m : BosonicMode D} {Ω : D} (hΩ : m.IsVacuum Ω)
    (hω : 0 < ω) (τ : ℝ) :
    ⟪Ω, ((R.unruhTransformation hω).transform m).numberOperator Ω⟫_ℂ =
      1 / (Real.exp (2 * π * ω / R.properAcceleration 0 τ) - 1) := by
  rw [R.properAcceleration_zero]
  exact (R.unruhTransformation hω).inner_numberOperator_transform_eq_one_div_exp_sub_one
    hΩ (R.unruhTransformation_ratio hω)

end RindlerFrame
