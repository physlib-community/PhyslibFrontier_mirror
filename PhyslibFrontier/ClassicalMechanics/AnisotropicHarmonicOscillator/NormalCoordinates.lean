/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.Basic
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# Normal coordinates of the anisotropic harmonic oscillator

## i. Overview

The normal coordinates of an anisotropic harmonic oscillator are canonical coordinates on phase
space in which every axis looks like an oscillator of unit mass and frequency. Let `m` be the mass
of the particle and `ω_i` the angular frequency of the axis `i`.

A vector `x = (x.1, x.2)` labels the linear observable `⟪x.1, q⟫ + ⟪x.2, p⟫` of the position `q`
and the momentum `p`. So `x.1` holds the coefficients of the positions and `x.2` those of the
momenta. In normal coordinates the coefficient of the position along the axis `i` is divided by
`√(m ω_i)`, and that of the momentum is multiplied by it.

The same map acts on points of phase space. As for `phaseSpaceFlow`, the point with momentum `p`
and position `q` is `ξ = (p, -q)`. The map takes its components along the axis `i` to the normal
momentum `p_i/√(m ω_i)` and to minus the normal position `√(m ω_i) q_i`.

The covariance of the ground state of the quantum oscillator in these coordinates, and its behaviour
under the classical flow, are in the file
`PhyslibFrontier/ClassicalMechanics/AnisotropicHarmonicOscillator/NormalVacuumCovariance.lean`.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.normalCoordinates` : the change to normal
  coordinates.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.symplecticForm_normalCoordinates` : it
  preserves the symplectic form.

## iii. Table of contents

- A. Normal coordinates

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., section 23 (linear
  oscillations and their normal coordinates). [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open Real Space

variable {d : ℕ} (S : AnisotropicHarmonicOscillator (Fin d))

/-!

## A. Normal coordinates

-/

/-- The normal coordinates of the oscillator on phase space. Take a vector `x` that labels the
linear observable `⟪x.1, q⟫ + ⟪x.2, p⟫` of the position `q` and the momentum `p`. Along each axis,
its coefficient of position is divided by the square root of the mass times the angular frequency of
that axis. Its coefficient of momentum is multiplied by this square root. -/
noncomputable def normalCoordinates : (Space d × Space d) ≃ₗ[ℝ] (Space d × Space d) where
  toFun x := (⟨fun i => x.1 i / √(S.m * (S.axisOscillator i).ω)⟩,
    ⟨fun i => √(S.m * (S.axisOscillator i).ω) * x.2 i⟩)
  invFun x := (⟨fun i => √(S.m * (S.axisOscillator i).ω) * x.1 i⟩,
    ⟨fun i => x.2 i / √(S.m * (S.axisOscillator i).ω)⟩)
  map_add' x y := by
    ext i <;> simp [Space.add_apply] <;> ring
  map_smul' c x := by
    ext i <;> simp [Space.smul_apply] <;> ring
  left_inv x := by
    ext i <;> simp [mul_div_cancel₀ _ (S.sqrt_m_mul_axisOscillator_ω_ne_zero i),
      mul_div_cancel_left₀ _ (S.sqrt_m_mul_axisOscillator_ω_ne_zero i)]
  right_inv x := by
    ext i <;> simp [mul_div_cancel₀ _ (S.sqrt_m_mul_axisOscillator_ω_ne_zero i),
      mul_div_cancel_left₀ _ (S.sqrt_m_mul_axisOscillator_ω_ne_zero i)]

/-- The coefficient of the position along the axis `i` in normal coordinates. -/
lemma normalCoordinates_apply_fst (x : Space d × Space d) (i : Fin d) :
    (S.normalCoordinates x).1 i = x.1 i / √(S.m * (S.axisOscillator i).ω) := rfl

/-- The coefficient of the momentum along the axis `i` in normal coordinates. -/
lemma normalCoordinates_apply_snd (x : Space d × Space d) (i : Fin d) :
    (S.normalCoordinates x).2 i = √(S.m * (S.axisOscillator i).ω) * x.2 i := rfl

/-- The change to normal coordinates preserves the symplectic form. -/
lemma symplecticForm_normalCoordinates (x y : Space d × Space d) :
    symplecticForm d (S.normalCoordinates x) (S.normalCoordinates y) = symplecticForm d x y := by
  simp only [symplecticForm_apply, Space.inner_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := S.sqrt_m_mul_axisOscillator_ω_ne_zero i
  simp only [normalCoordinates_apply_fst, normalCoordinates_apply_snd]
  field_simp

end ClassicalMechanics.AnisotropicHarmonicOscillator
