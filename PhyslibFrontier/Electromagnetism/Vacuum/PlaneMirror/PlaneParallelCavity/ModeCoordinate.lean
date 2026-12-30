/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ModeOscillator
/-!

# Classical oscillator coordinate of a polarized cavity mode

## i. Overview

For one linear polarization the generalized velocity is half the electric field component
along the polarization at an antinode, multiplied by the sign of the spatial sine profile
there. The corresponding coordinate oscillates in quadrature
with the electric field. Its kinetic and potential energies reproduce the separate electric
and magnetic energies of the Maxwell mode over a transverse area `A`. The transverse profile
is uniform. The area is a normalization convention and introduces no lateral boundaries.

We use real time in the oscillator equation and evaluate it at `t.val` for Maxwell fields
at time `t`. The amplitude `E` refers to the incident wave, not the standing wave.
A unit vector `u` in the transverse plane selects the polarization.

## ii. Key results

- `modeCoordinate_deriv_deriv` : the classical oscillator equation.
- `modeX_integral_electricField_norm_sq_eq_deriv_modeCoordinate` : kinetic energy.
- `modeX_integral_magneticFieldMatrix_sq_eq_modeCoordinate` : potential energy.

## iii. Table of contents

- A. Motion of the oscillator
- B. Electric field and energy
- C. Magnetic energy

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.6 (Resonant Cavities).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open Real Constants

variable {d : ℕ} (C : PlaneParallelCavity d) (𝓕 : FreeSpace) {A : ℝ} (hA : 0 < A)
  {m : ℕ} (hm : m ≠ 0) (E φ : ℝ)

/-!

## A. Motion of the oscillator

-/

/-- Classical coordinate at time `s` for longitudinal mode `m` with incident electric
amplitude `E` and phase `φ` in vacuum `𝓕`. The coordinate has units of vector potential. -/
noncomputable def modeCoordinate (_hm : m ≠ 0) (E φ : ℝ) (s : ℝ) : ℝ :=
  let ω := 2 * π * C.resonantFrequency 𝓕.c m
  (-(E / ω) * cos (ω * s + φ))

lemma modeCoordinate_eq (s : ℝ) :
    C.modeCoordinate 𝓕 hm E φ s =
      -(E / (C.modeOscillator 𝓕 hA hm).ω) * cos ((C.modeOscillator 𝓕 hA hm).ω * s + φ) := rfl

/-- The generalized velocity of the polarized cavity mode oscillates with the incident
electric amplitude. -/
lemma deriv_modeCoordinate (s : ℝ) :
    deriv (C.modeCoordinate 𝓕 hm E φ) s = E * sin (2 * π * C.resonantFrequency 𝓕.c m * s + φ) := by
  let ω := 2 * π * C.resonantFrequency 𝓕.c m
  have := C.resonantFrequency_pos 𝓕.c hm
  have h := (((hasDerivAt_id' s).const_mul ω).add_const φ).cos.const_mul (-(E / ω))
  refine h.deriv.trans ?_
  dsimp [ω] at *
  field_simp

/-- A linearly polarized cavity mode obeys the free harmonic oscillator equation. -/
lemma modeCoordinate_deriv_deriv (s : ℝ) :
    deriv (deriv (C.modeCoordinate 𝓕 hm E φ)) s =
      -(C.modeOscillator 𝓕 hA hm).ω ^ 2 * C.modeCoordinate 𝓕 hm E φ s := by
  rw [show deriv (C.modeCoordinate 𝓕 hm E φ) = _ from funext (C.deriv_modeCoordinate 𝓕 hm E φ),
    modeCoordinate_eq C 𝓕 hA hm, ← modeOscillator_ω C 𝓕 hA hm]
  let Q := C.modeOscillator 𝓕 hA hm
  have h := (((hasDerivAt_id' s).const_mul Q.ω).add_const φ).sin.const_mul E
  refine h.deriv.trans ?_
  have := Q.hω
  dsimp [Q] at *
  field_simp

variable {L : ℝ} (hL : 0 < L) (u : Fin d → ℝ) (t : Time)

local notation "X" => (normalX L hL : PlaneParallelCavity d.succ)

/-!

## B. Electric field and energy

-/

/-- Each transverse electric field component of a linearly polarized mode is proportional
to the generalized velocity. -/
lemma modeX_electricField_succ_eq_deriv_modeCoordinate (x : Space d.succ) (i : Fin d) :
    (modeX 𝓕 L hL m (fun j => E * u j) (fun _ => φ)).electricField 𝓕.c t x i.succ =
      2 * u i * deriv ((X).modeCoordinate 𝓕 hm E φ) t.val * sin (m * π * x 0 / L) := by
  rw [modeX_electricField_succ 𝓕 hL hm, deriv_modeCoordinate]
  ring

variable (hu : ∑ i, u i ^ 2 = 1) {p : ℝ → Space d.succ} (hp : ∀ s, p s 0 = s)

include hu hp

/-- The electric energy of a linearly polarized cavity mode equals the oscillator's
kinetic energy. -/
lemma modeX_integral_electricField_norm_sq_eq_deriv_modeCoordinate :
    A * (∫ s in -L..0, 𝓕.ε₀ / 2 *
      ‖(modeX 𝓕 L hL m (fun i => E * u i) (fun _ => φ)).electricField 𝓕.c t (p s)‖ ^ 2) =
      ((X).modeOscillator 𝓕 hA hm).m / 2 * (deriv ((X).modeCoordinate 𝓕 hm E φ) t.val) ^ 2 := by
  rw [modeX_integral_electricField_norm_sq 𝓕 hL hm _ _ t hp, modeOscillator_m,
    deriv_modeCoordinate, two_pi_mul_resonantFrequency, normalX_length]
  simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, hu]
  ring

/-!

## C. Magnetic energy

-/

/-- The magnetic energy of a linearly polarized cavity mode equals the oscillator's
potential energy. -/
lemma modeX_integral_magneticFieldMatrix_sq_eq_modeCoordinate :
    A * (∫ s in -L..0, 1 / (4 * 𝓕.μ₀) * ∑ i, ∑ j,
      (modeX 𝓕 L hL m (fun k => E * u k) (fun _ => φ)).magneticFieldMatrix
        𝓕.c t (p s) (i, j) ^ 2) =
      ((X).modeOscillator 𝓕 hA hm).m / 2 * ((X).modeOscillator 𝓕 hA hm).ω ^ 2 *
        ((X).modeCoordinate 𝓕 hm E φ t.val) ^ 2 := by
  rw [modeX_integral_magneticFieldMatrix_sq 𝓕 hL hm _ _ t hp, modeOscillator_m,
    modeCoordinate_eq X 𝓕 hA hm, modeOscillator_ω, two_pi_mul_resonantFrequency, normalX_length]
  simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, hu]
  have := 𝓕.c.val_pos
  field_simp

end Electromagnetism.PlaneParallelCavity
