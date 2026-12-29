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
- `HarmonicChain.planeWave_zero_zero` : its value at the origin.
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

/-- The atom at site zero starts with unit displacement. -/
@[simp] lemma planeWave_zero_zero (k ω : ℝ) : C.planeWave k ω 0 0 = 1 := by
  simp [planeWave]

/-- The velocity of a wave of wavenumber `k` and angular frequency `ω` at site `n` and time `t`
is `ω sin(n k a - ω t)`, where `a` is the lattice spacing. -/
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

/-- For a plane wave of wavenumber `k`, the net spring force on each atom is proportional to its
displacement, with a coefficient that depends on the chain and `k`. -/
lemma force_planeWave (k ω : ℝ) (n : ℤ) (t : ℝ) :
    C.force (C.planeWave k ω) n t =
      -4 * C.springConstant * sin (k * C.spacing / 2) ^ 2 * C.planeWave k ω n t := by
  have h : cos (k * C.spacing) = 1 - 2 * sin (k * C.spacing / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), ← mul_div_assoc] using
      Real.cos_two_mul_eq_one_sub (k * C.spacing / 2)
  simp only [force, planeWave, Int.cast_add, Int.cast_sub, Int.cast_one]
  rw [show (n + 1 : ℝ) * (k * C.spacing) - ω * t =
    n * (k * C.spacing) - ω * t + k * C.spacing by ring,
    show (n - 1 : ℝ) * (k * C.spacing) - ω * t =
    n * (k * C.spacing) - ω * t - k * C.spacing by ring,
    cos_add, cos_sub _ (k * C.spacing), h]
  ring

/-- A plane wave of nonnegative frequency satisfies the equations of motion exactly when its
frequency equals the normal-mode frequency. -/
lemma equationOfMotion_planeWave_iff (k ω : ℝ) (hω : 0 ≤ ω) :
    C.EquationOfMotion (C.planeWave k ω) ↔ ω = C.dispersion k := by
  have hf (n : ℤ) (t : ℝ) : C.force (C.planeWave k ω) n t / C.mass =
      -(C.dispersion k ^ 2) * C.planeWave k ω n t := by
    rw [C.force_planeWave, C.dispersion_sq]
    ring
  constructor
  · intro h
    have he := (C.hasDerivAt_deriv_planeWave k ω 0 0).unique (h 0 0).2
    rw [hf] at he
    apply (sq_eq_sq₀ hω (C.dispersion_nonneg k)).mp
    simpa only [C.planeWave_zero_zero, mul_one, neg_inj] using he
  · intro h n t
    refine ⟨(C.hasDerivAt_planeWave k ω n t).differentiableAt, ?_⟩
    rw [hf, ← h]
    exact C.hasDerivAt_deriv_planeWave k ω n t

end Physlib.CondensedMatter.HarmonicChain
