/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.HarmonicChain.Dispersion
public import PhyslibFrontier.CondensedMatter.LatticeModels.HarmonicChain.EquationOfMotion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# Plane waves of the monatomic harmonic chain

## i. Overview

For a cosine wave each mass feels a force proportional to its displacement.
Matching this force to the acceleration fixes the frequency at each wavenumber.

## ii. Key results

- `HarmonicChain.planeWave` : a unit-amplitude plane wave.
- `HarmonicChain.equationOfMotion_planeWave_iff_sq_eq` : the dispersion relation for either
  sign of the frequency.
- `HarmonicChain.equationOfMotion_planeWave_iff` : the frequencies that solve the equations of
  motion.

## iii. Table of contents

- A. Plane waves

## iv. References

* David Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public noncomputable section

open Real

namespace Physlib.CondensedMatter.HarmonicChain

variable (C : HarmonicChain)

/-!

## A. Plane waves

-/

/-- Unit-amplitude wave of wavenumber `k` and angular frequency `ω` at site `n` and time `t`. -/
def planeWave (k ω : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  cos (n * (k * C.spacing) - ω * t)

/-- The plane wave has unit displacement at the origin at time zero. -/
@[simp] lemma planeWave_zero_zero (k ω : ℝ) : C.planeWave k ω 0 0 = 1 := by
  simp [planeWave]

/-- The velocity of each atom in a plane wave varies sinusoidally in time. -/
lemma hasDerivAt_planeWave (k ω : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (C.planeWave k ω n) (ω * sin (n * (k * C.spacing) - ω * t)) t := by
  convert (((hasDerivAt_id' t).const_mul ω).const_sub (n * (k * C.spacing))).cos using 1
  · rfl
  · ring

/-- In a plane wave, each atom's acceleration equals its displacement multiplied by
minus the square of the angular frequency. -/
lemma hasDerivAt_deriv_planeWave (k ω : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (deriv (C.planeWave k ω n)) (-(ω ^ 2) * C.planeWave k ω n t) t := by
  rw [show deriv (C.planeWave k ω n) = _ from
    funext fun s => (C.hasDerivAt_planeWave k ω n s).deriv]
  convert ((((hasDerivAt_id' t).const_mul ω).const_sub (n * (k * C.spacing))).sin.const_mul ω)
    using 1
  simp only [planeWave]
  ring

/-- In a plane wave each atom feels a restoring force proportional to its displacement. -/
lemma force_planeWave (k ω : ℝ) (n : ℤ) (t : ℝ) :
    C.force (C.planeWave k ω) n t =
      -4 * C.springConstant * sin (k * C.spacing / 2) ^ 2 * C.planeWave k ω n t := by
  simp only [force, planeWave, Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul,
    one_mul, sin_sq_eq_half_sub, two_mul (k * C.spacing / 2), add_halves]
  rw [add_sub_right_comm _ (k * C.spacing), sub_right_comm _ (k * C.spacing),
    cos_add, cos_sub _ (k * C.spacing)]
  ring

/-- A plane wave solves the equations of motion exactly when its squared frequency matches
that of the normal mode at the same wavenumber. -/
lemma equationOfMotion_planeWave_iff_sq_eq (k ω : ℝ) :
    C.EquationOfMotion (C.planeWave k ω) ↔ ω ^ 2 = C.dispersion k ^ 2 := by
  have hf (n : ℤ) (t : ℝ) : C.force (C.planeWave k ω) n t / C.mass =
      -(C.dispersion k ^ 2) * C.planeWave k ω n t := by
    rw [C.force_planeWave, C.dispersion_sq]
    ring
  constructor
  · intro h
    have he := (C.hasDerivAt_deriv_planeWave k ω 0 0).unique (h 0 0).2
    rw [hf] at he
    simpa only [C.planeWave_zero_zero, mul_one, neg_inj] using he
  · intro h n t
    refine ⟨(C.hasDerivAt_planeWave k ω n t).differentiableAt, ?_⟩
    rw [hf, ← h]
    exact C.hasDerivAt_deriv_planeWave k ω n t

/-- A plane wave of nonnegative frequency satisfies the equations of motion exactly when its
frequency equals the normal-mode frequency. -/
lemma equationOfMotion_planeWave_iff (k ω : ℝ) (hω : 0 ≤ ω) :
    C.EquationOfMotion (C.planeWave k ω) ↔ ω = C.dispersion k := by
  rw [C.equationOfMotion_planeWave_iff_sq_eq, sq_eq_sq₀ hω (C.dispersion_nonneg k)]

end Physlib.CondensedMatter.HarmonicChain
