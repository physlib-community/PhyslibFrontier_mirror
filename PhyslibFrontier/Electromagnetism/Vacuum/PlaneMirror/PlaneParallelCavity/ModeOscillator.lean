/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ModeXEnergy
/-!

# The quantum oscillator of a plane-parallel cavity mode

## i. Overview

We retain one longitudinal resonance and one linear polarization. We use a transverse
normalization area, as for periodic transverse boundary conditions, not side walls.
The generalized coordinate is the coefficient of the standing vector potential divided
by two, up to sign. Its time derivative sets the electric amplitude at an antinode.
The effective mass is fixed by the integrated electric energy. `ModeCoordinate` checks
both terms of the oscillator energy against the classical Maxwell solution.

Quantization is an additional physical postulate. We use the Schrödinger representation
of this oscillator, not a quantization of the entire electromagnetic field. The coordinate
of its wavefunction is a mode amplitude, not a photon position.

## ii. Key results

- `modeOscillator` : the oscillator for one cavity resonance.
- `modeOscillator_schrodingerOperator_eigenfunction` : the stationary Schrödinger equation.
- `modeOscillator_eigenValue_sub_zero` : energy above vacuum for a given photon count.
- `modeX_integral_energyDensity_eq_modeOscillator_eigenValue_sub_zero_iff` : matching a
  classical energy to a quantum excitation energy.

## iii. Table of contents

- A. Oscillator parameters
- B. Photon number states
- C. Excitation energies
- D. Energy calibration

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.6 (Resonant Cavities).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open QuantumMechanics.OneDimension Constants Real

variable {d : ℕ} (C : PlaneParallelCavity d) (𝓕 : FreeSpace) {A : ℝ} (hA : 0 < A)
  {m : ℕ} (hm : m ≠ 0)

/-!

## A. Oscillator parameters

-/

/-- The quantum oscillator for a single linear polarization of longitudinal mode `m`
in vacuum `𝓕` with transverse normalization area `A`. At an antinode, take half the electric field
component along the polarization and multiply by the sign of the spatial sine profile
there to obtain the generalized velocity. -/
noncomputable def modeOscillator : HarmonicOscillator where
  m := 2 * A * 𝓕.ε₀ * C.length
  ω := 2 * π * C.resonantFrequency 𝓕.c m
  hm := by have := C.length_pos; have := 𝓕.ε₀_pos; positivity
  hω := mul_pos (by positivity) (C.resonantFrequency_pos 𝓕.c hm)

lemma modeOscillator_m : (C.modeOscillator 𝓕 hA hm).m = 2 * A * 𝓕.ε₀ * C.length := rfl

lemma modeOscillator_ω : (C.modeOscillator 𝓕 hA hm).ω =
    2 * π * C.resonantFrequency 𝓕.c m := rfl

/-!

## B. Photon number states

-/

/-- The photon number states of a single polarized cavity mode are orthonormal. -/
lemma modeOscillator_eigenfunction_orthonormal :
    Orthonormal ℂ (fun n => QuantumMechanics.OneDimension.HilbertSpace.mk
      ((C.modeOscillator 𝓕 hA hm).eigenfunction_memHS n)) :=
  (C.modeOscillator 𝓕 hA hm).eigenfunction_orthonormal

/-- The energy of a photon number state includes half a quantum of vacuum energy. -/
lemma modeOscillator_eigenValue (n : ℕ) :
    (C.modeOscillator 𝓕 hA hm).eigenValue n =
      (n + 1 / 2) * ℏ * (2 * π * C.resonantFrequency 𝓕.c m) := rfl

/-- Each photon number state solves the stationary Schrödinger equation for its cavity mode. -/
lemma modeOscillator_schrodingerOperator_eigenfunction (n : ℕ) (q : ℝ) :
    let Q := C.modeOscillator 𝓕 hA hm
    Q.schrodingerOperator (Q.eigenfunction n) q =
      (((n + 1 / 2) * ℏ * (2 * π * C.resonantFrequency 𝓕.c m) : ℝ) : ℂ) * Q.eigenfunction n q := by
  exact (C.modeOscillator 𝓕 hA hm).schrodingerOperator_eigenfunction n q

/-!

## C. Excitation energies

-/

/-- Adding one photon raises the energy by Planck's constant times the resonant frequency. -/
lemma modeOscillator_eigenValue_succ_sub (n : ℕ) :
    (C.modeOscillator 𝓕 hA hm).eigenValue (n + 1) -
      (C.modeOscillator 𝓕 hA hm).eigenValue n = ℏ * (2 * π * C.resonantFrequency 𝓕.c m) := by
  rw [modeOscillator_eigenValue, modeOscillator_eigenValue]
  push_cast
  ring

/-- The energy above vacuum is proportional to the number of photons in the cavity mode. -/
lemma modeOscillator_eigenValue_sub_zero (n : ℕ) :
    (C.modeOscillator 𝓕 hA hm).eigenValue n -
      (C.modeOscillator 𝓕 hA hm).eigenValue 0 = n * ℏ * (2 * π * C.resonantFrequency 𝓕.c m) := by
  rw [modeOscillator_eigenValue, modeOscillator_eigenValue]
  push_cast
  ring

/-!

## D. Energy calibration

-/

variable {L : ℝ} (hL : 0 < L) (E φ : ℝ) (u : Fin d → ℝ) (t : Time)
  (hu : ∑ i, u i ^ 2 = 1) {p : ℝ → Space d.succ} (hp : ∀ s, p s 0 = s)

local notation "X" => (normalX L hL : PlaneParallelCavity d.succ)

include hu hp

/-- The squared incident amplitude fixes when a classical polarized mode stores the energy
of a given photon count above vacuum. -/
lemma modeX_integral_energyDensity_eq_modeOscillator_eigenValue_sub_zero_iff (n : ℕ) :
    A * (∫ s in -L..0,
      (modeX 𝓕 L hL m (fun i => E * u i) (fun _ => φ)).energyDensity 𝓕 t (p s)) =
        ((X).modeOscillator 𝓕 hA hm).eigenValue n - ((X).modeOscillator 𝓕 hA hm).eigenValue 0 ↔
      E ^ 2 = n * ℏ * (2 * π * (X).resonantFrequency 𝓕.c m) / (A * 𝓕.ε₀ * L) := by
  rw [modeX_integral_energyDensity 𝓕 hL hm _ _ t hp, modeOscillator_eigenValue_sub_zero,
    eq_div_iff (mul_pos (mul_pos hA 𝓕.ε₀_pos) hL).ne']
  simp only [mul_pow, ← Finset.mul_sum, hu]
  ring_nf

end Electromagnetism.PlaneParallelCavity
