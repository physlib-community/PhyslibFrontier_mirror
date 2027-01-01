/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibFrontier.ClassicalMechanics.Vibrations.CoupledOscillators.Ring.Basic
/-!

# Normal modes of a ring of coupled oscillators

## i. Overview

The stiffness matrix of a ring of coupled oscillators is invariant under rotating the ring.
Its eigenvectors are therefore plane waves. The plane wave of wavenumber `k` is
`j ↦ stdAddChar (-(j * k))`, where `stdAddChar (-(j * k))` is the phase `e^{-2πi jk/N}`. This is
the kernel of the discrete Fourier transform on `ZMod N`.

The plane wave is an eigenvector of the stiffness matrix. Its eigenvalue is `m` times the squared
angular frequency `ringFrequencySq` of the normal mode. This squared frequency is
`(μ + 4 κ sin²(π k.val / N)) / m`. Here `k.val` is the representative of `k` between `0` and
`N - 1`. This formula is the lattice dispersion relation. At small wavenumbers it approaches the
dispersion relation of the Klein–Gordon field with mass squared `μ / m`.

## ii. Key results

- `ClassicalMechanics.CoupledOscillators.ringFrequencySq` : the squared normal-mode frequency.
- `ClassicalMechanics.CoupledOscillators.ring_sum_K_mul_stdAddChar` : plane waves are
  eigenvectors of the stiffness matrix.
- `ClassicalMechanics.CoupledOscillators.ringFrequencySq_nonneg` : the squared frequency is
  nonnegative when the springs have nonnegative constants.
- `ClassicalMechanics.CoupledOscillators.ringFrequencySq_neg` : the squared frequency is even in
  the wavenumber.

## iii. Table of contents

- A. Normal-mode frequency
- B. Plane waves as eigenvectors

## iv. References

* L. D. Landau and E. M. Lifshitz, Mechanics, 3rd ed., section 23 (oscillations of systems
  with more than one degree of freedom). [ref: landau_mechanics]
* D. Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public section

namespace ClassicalMechanics.CoupledOscillators

open Complex ZMod

variable (N : ℕ) [NeZero N] (m κ μ : ℝ)

/-!

## A. Normal-mode frequency

-/

/-- The squared angular frequency of the normal mode of wavenumber `k` of a ring of `N`
oscillators of mass `m`, nearest-neighbour spring constant `κ` and anchoring spring constant
`μ`. -/
noncomputable def ringFrequencySq (k : ZMod N) : ℝ :=
  (μ + 4 * κ * Real.sin (Real.pi * k.val / N) ^ 2) / m

omit [NeZero N] in
lemma ringFrequencySq_eq_sin (k : ZMod N) :
    ringFrequencySq N m κ μ k =
      (μ + 4 * κ * Real.sin (Real.pi * k.val / N) ^ 2) / m := rfl

omit [NeZero N] in
/-- The squared normal-mode frequency of a ring can be written using the cosine of the phase
advance between neighbouring oscillators. -/
lemma ringFrequencySq_eq_cos (k : ZMod N) :
    ringFrequencySq N m κ μ k =
      (2 * κ + μ - 2 * κ * Real.cos (2 * Real.pi * k.val / N)) / m := by
  have h : 2 * Real.pi * k.val / N = 2 * (Real.pi * k.val / N) := by ring
  rw [ringFrequencySq_eq_sin, h, Real.cos_two_mul, Real.cos_sq']
  ring

/-- The squared normal-mode frequency of a ring is even in the wavenumber. -/
lemma ringFrequencySq_neg (k : ZMod N) :
    ringFrequencySq N m κ μ (-k) = ringFrequencySq N m κ μ k := by
  rw [ringFrequencySq_eq_cos, ringFrequencySq_eq_cos]
  by_cases hk : k = 0
  · simp [hk]
  · have : NeZero k := ⟨hk⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have : 2 * Real.pi * ((-k).val : ℝ) / N = 2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / N := by
      rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt k).le]
      field_simp
    rw [this, Real.cos_two_pi_sub]

omit [NeZero N] in
/-- For nonnegative spring constants, the squared normal-mode frequency of a ring is
nonnegative. -/
lemma ringFrequencySq_nonneg (hm : 0 < m) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (k : ZMod N) :
    0 ≤ ringFrequencySq N m κ μ k := by
  rw [ringFrequencySq_eq_sin]
  positivity

/-!

## B. Plane waves as eigenvectors

-/

/-- A plane wave is an eigenvector of the stiffness matrix of a ring, with eigenvalue the mass
times the squared normal-mode frequency. -/
lemma ring_sum_K_mul_stdAddChar (hm : 0 < m) (i k : ZMod N) :
    ∑ j, (((ring N m κ μ hm).K i j : ℝ) : ℂ) * stdAddChar (-(j * k)) =
      ((m * ringFrequencySq N m κ μ k : ℝ) : ℂ) * stdAddChar (-(i * k)) := by
  have h := ring_sum_K_smul N m κ μ hm (fun j : ZMod N => stdAddChar (-(j * k))) i
  simp only [Complex.real_smul] at h
  rw [h]
  have h1 : stdAddChar (-((i + 1) * k)) = stdAddChar (-(i * k)) * stdAddChar (-k) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : stdAddChar (-((i - 1) * k)) = stdAddChar (-(i * k)) * stdAddChar k := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h3 : stdAddChar k + stdAddChar (-k) =
      ((2 * Real.cos (2 * Real.pi * k.val / N) : ℝ) : ℂ) := by
    rw [AddChar.map_neg_eq_conj, Complex.add_conj]
    congr 2
    rw [stdAddChar_apply, ZMod.toCircle_apply]
    have : (2 * Real.pi * I * (k.val : ℂ) / N) = ((2 * Real.pi * k.val / N : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [this, exp_ofReal_mul_I_re]
  have h4 : m * ringFrequencySq N m κ μ k =
      2 * κ + μ - 2 * κ * Real.cos (2 * Real.pi * k.val / N) := by
    rw [ringFrequencySq_eq_cos]
    field_simp
  rw [h1, h2, h4]
  push_cast at h3 ⊢
  linear_combination (-(κ : ℂ) * stdAddChar (-(i * k))) * h3

end ClassicalMechanics.CoupledOscillators
