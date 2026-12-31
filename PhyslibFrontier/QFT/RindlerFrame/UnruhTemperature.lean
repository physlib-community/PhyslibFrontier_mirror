/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.RindlerFrame.UnruhTransformation
public import Mathlib.Tactic.Variable
public import Physlib.Relativity.SpeedOfLight
public import Physlib.Thermodynamics.Temperature.Basic
/-!

# Unruh temperature at the Rindler origin

## i. Overview

At the Rindler origin the angular frequency is measured in proper time. In natural
units the acceleration scale is also the proper acceleration. With time in seconds
and both Minkowski coordinates in seconds, the scale is instead the proper acceleration
in metres per second squared divided by the speed of light in metres per second.

We express the single-mode vacuum mean in Planck form in both conventions. The SI
formula takes the reduced Planck constant in joule seconds and the Boltzmann constant
in joules per kelvin. The mode energy is then in joules and the temperature in kelvin.

## ii. Key results

- `RindlerFrame.inner_numberOperator_eq_one_div_exp_unruhTemperature`
- `RindlerFrame.unruhTemperatureSI_toReal`
- `RindlerFrame.inner_numberOperator_eq_one_div_exp_unruhTemperatureSI`

## iii. Table of contents

- A. Natural units
- B. SI units

## iv. References

* L. C. B. Crispino, A. Higuchi and G. E. A. Matsas, The Unruh effect and its applications,
  [equations (2.66)–(2.70)](https://arxiv.org/pdf/0710.5373#page=8). [ref: crispino2008_unruh]

-/

@[expose] public noncomputable section

namespace RindlerFrame

open QuantumMechanics Real
open scoped InnerProductSpace

/-- The common invariant domain of the bosonic ladder operators need not be complete. -/
@[variable_alias]
private structure BosonicModeDomain (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {D : Type*}
variable? [BosonicModeDomain D] => [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable (R : RindlerFrame) {ω : ℝ} {m : BosonicMode D} {Ω : D}

/-!
## A. Natural units
-/

/-- The Unruh temperature at the Rindler origin in natural units. -/
def unruhTemperature : Temperature :=
  ⟨⟨R.accelerationScale / (2 * π), (div_pos R.accelerationScale_pos (by positivity)).le⟩⟩

lemma unruhTemperature_toReal :
    (R.unruhTemperature : ℝ) = R.accelerationScale / (2 * π) := rfl

lemma unruhTemperature_pos : 0 < (R.unruhTemperature : ℝ) := by
  rw [R.unruhTemperature_toReal]
  exact div_pos R.accelerationScale_pos (by positivity)

/-- The vacuum mean occupation at the Rindler origin follows the Planck distribution
at the Unruh temperature in natural units. -/
lemma inner_numberOperator_eq_one_div_exp_unruhTemperature (hΩ : m.IsVacuum Ω) (hω : 0 < ω) :
    ⟪Ω, ((R.unruhTransformation hω).transform m).numberOperator Ω⟫_ℂ =
      1 / (Real.exp (ω / (R.unruhTemperature : ℝ)) - 1) := by
  rw [R.inner_numberOperator_unruhTransformation hΩ hω 0, R.properAcceleration_zero,
    R.unruhTemperature_toReal, div_div_eq_mul_div, mul_comm ω]

/-!
## B. SI units
-/

variable (c : SpeedOfLight) {a : ℝ} (ha : 0 < a)

/-- The Rindler frame with SI proper acceleration `a` at its spatial origin
and speed of light `c`. -/
def ofProperAccelerationSI (ha : 0 < a) : RindlerFrame where
  accelerationScale := a / (c : ℝ)
  accelerationScale_pos := div_pos ha c.val_pos

lemma accelerationScale_ofProperAccelerationSI :
    (ofProperAccelerationSI c ha).accelerationScale = a / (c : ℝ) := rfl

/-- Multiplying the proper-time rate of rapidity at the Rindler spatial origin
by the speed of light
recovers the prescribed SI acceleration. -/
lemma properAcceleration_zero_ofProperAccelerationSI (τ : ℝ) :
    (c : ℝ) * (ofProperAccelerationSI c ha).properAcceleration 0 τ = a := by
  rw [properAcceleration_zero, accelerationScale_ofProperAccelerationSI]
  exact mul_div_cancel₀ a c.val_pos.ne'

variable (kB : BoltzmannConstant) {ℏ : ℝ} (hℏ : 0 < ℏ)

/-- The Unruh temperature in kelvin for SI acceleration `a`, speed of light `c`,
Boltzmann constant `kB` and reduced Planck constant `ℏ`. -/
def unruhTemperatureSI (ha : 0 < a) (hℏ : 0 < ℏ) : Temperature :=
  ⟨⟨ℏ * a / (2 * π * (c : ℝ) * (kB : ℝ)),
    (div_pos (mul_pos hℏ ha) (mul_pos (mul_pos (by positivity) c.val_pos) kB.val_pos)).le⟩⟩

lemma unruhTemperatureSI_toReal :
    (unruhTemperatureSI c kB ha hℏ : ℝ) = ℏ * a / (2 * π * (c : ℝ) * (kB : ℝ)) := rfl

lemma unruhTemperatureSI_pos : 0 < (unruhTemperatureSI c kB ha hℏ : ℝ) := by
  rw [unruhTemperatureSI_toReal]
  exact div_pos (mul_pos hℏ ha) (mul_pos (mul_pos (by positivity) c.val_pos) kB.val_pos)

/-- The mode energy times the inverse Unruh temperature in SI equals the ratio of
angular frequency to Unruh temperature in natural units. -/
lemma β_unruhTemperatureSI_mul_eq_div_unruhTemperature (ω : ℝ) :
    (Temperature.β kB (unruhTemperatureSI c kB ha hℏ) : ℝ) * (ℏ * ω) =
      ω / ((ofProperAccelerationSI c ha).unruhTemperature : ℝ) := by
  rw [Temperature.β_toReal, unruhTemperatureSI_toReal, unruhTemperature_toReal,
    accelerationScale_ofProperAccelerationSI]
  have := c.val_pos
  have := kB.val_pos
  field_simp

/-- The vacuum mean occupation at the Rindler origin follows the Planck distribution
at the SI Unruh temperature. -/
lemma inner_numberOperator_eq_one_div_exp_unruhTemperatureSI (hΩ : m.IsVacuum Ω) (hω : 0 < ω) :
    ⟪Ω, (((ofProperAccelerationSI c ha).unruhTransformation hω).transform m).numberOperator Ω⟫_ℂ =
      1 / (Real.exp ((Temperature.β kB (unruhTemperatureSI c kB ha hℏ) : ℝ) * (ℏ * ω)) - 1) := by
  rw [β_unruhTemperatureSI_mul_eq_div_unruhTemperature]
  exact (ofProperAccelerationSI c ha).inner_numberOperator_eq_one_div_exp_unruhTemperature hΩ hω

end RindlerFrame
