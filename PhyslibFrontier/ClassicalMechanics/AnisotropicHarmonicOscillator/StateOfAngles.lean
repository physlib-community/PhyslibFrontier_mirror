/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.AxisPhasor
public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.LiouvilleIntegrable
/-!

# The state of the anisotropic harmonic oscillator with given angles

## i. Overview

The state of an anisotropic harmonic oscillator can be described axis by axis, by the energy of
the axis and an angle. The angle is a point of the unit circle. It is the direction of the phasor
of the axis, whose modulus is `√(2 * m * c i)` when the axis has energy `c i` and the mass is `m`.

This file builds the state from the energies and the angles. When every energy is positive, the
state lies on the level set of those energies.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.stateOfAngles` : the state with given energies
  and angles of the axes.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.axisPhasor_stateOfAngles` : the phasor of each
  axis in that state.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.stateOfAngles_mem_liouvilleIntegrable_levelSet`
  states that the state lies on the level set of positive energies.

## iii. Table of contents

- A. The state
- B. The state lies on the level set

## iv. References

* A. Torrielli, Lectures on Classical Integrability, Section 2.2 (action-angle variables).
  <https://ar5iv.labs.arxiv.org/html/1606.02946#S2.SS2>. [ref: torrielli2016integrability]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open WithLp

variable {ι : Type} (S : AnisotropicHarmonicOscillator ι)

/-!

## A. The state

-/

/-- The state of the anisotropic harmonic oscillator with the angle `z i` on each axis `i`. Its
phasor on that axis has the direction `z i` and the modulus `√(2 * m * c i)`, where `m` is the mass
and `c i` the energy of the axis. -/
noncomputable def stateOfAngles (c : ι → ℝ) (z : ι → Circle) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (toLp 2 fun i => √(2 * S.m * c i) * (z i : ℂ).re,
    toLp 2 fun i => √(2 * S.m * c i) * (z i : ℂ).im / (S.m * (S.axisOscillator i).ω))

@[simp]
lemma stateOfAngles_fst_apply (c : ι → ℝ) (z : ι → Circle) (i : ι) :
    (S.stateOfAngles c z).1 i = √(2 * S.m * c i) * (z i : ℂ).re := rfl

@[simp]
lemma stateOfAngles_snd_apply (c : ι → ℝ) (z : ι → Circle) (i : ι) :
    (S.stateOfAngles c z).2 i =
      √(2 * S.m * c i) * (z i : ℂ).im / (S.m * (S.axisOscillator i).ω) := rfl

/-- The state with given energies of the axes depends continuously on its angles. -/
@[fun_prop]
lemma continuous_stateOfAngles (c : ι → ℝ) : Continuous (S.stateOfAngles c) := by
  refine Continuous.prodMk ?_ ?_
  all_goals
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fun_prop

/-- On each axis, the phasor of the state with given angles has modulus `√(2 * m * c i)` and the
direction of that angle, where `m` is the mass and `c i` the energy of the axis. -/
lemma axisPhasor_stateOfAngles (c : ι → ℝ) (z : ι → Circle) (i : ι) :
    S.axisPhasor i (S.stateOfAngles c z).1 (S.stateOfAngles c z).2 =
      √(2 * S.m * c i) * (z i : ℂ) := by
  have := S.m_ne_zero
  have := (S.axisOscillator i).ω_ne_zero
  apply Complex.ext
  · simp
  · simp only [axisPhasor_im, stateOfAngles_snd_apply, Complex.im_ofReal_mul]
    field_simp

/-!

## B. The state lies on the level set

-/

variable [Fintype ι]

/-- The state with given angles and positive energies of the axes lies on the level set of those
energies. -/
lemma stateOfAngles_mem_liouvilleIntegrable_levelSet {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (z : ι → Circle) : S.stateOfAngles c z ∈ S.liouvilleIntegrable.levelSet c := by
  refine S.mem_liouvilleIntegrable_levelSet_iff.mpr fun i => ⟨hc i, ?_⟩
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero S.m_ne_zero) ?_
  rw [← normSq_axisPhasor, axisPhasor_stateOfAngles, Complex.normSq_mul, Complex.normSq_ofReal,
    Circle.normSq_coe, mul_one,
    Real.mul_self_sqrt (S.two_mul_m_mul_pos (hc i)).le]

end ClassicalMechanics.AnisotropicHarmonicOscillator
