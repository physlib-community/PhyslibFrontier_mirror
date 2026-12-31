/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ResonantFrequency
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.SatisfiesBoundaryCondition.Basic
/-!

# Round trips in a plane-parallel cavity

## i. Overview

A pulse travelling normally between two perfectly conducting mirrors returns to its starting
point after travelling twice the cavity length. We study a vacuum plane wave and its image in
the first mirror. We do not assume a sinusoidal profile. At the second mirror the two waves
sample the incident profile at phases separated by twice the cavity length. The boundary
condition equates their tangential components before reflection. Gauss's law fixes the normal
component up to a constant, so the entire profile repeats.

The round-trip time is therefore a period of the fields, not necessarily their shortest period.
The reciprocal of this time is the spacing between consecutive resonant frequencies.

## ii. Key results

- `PlaneParallelCavity.roundTripTime` : the time for a pulse to travel to the other mirror and back.
- `PlaneParallelCavity.electricField_add_imagePotential_roundTripTime` : recurrence of the
  total electric field.

## iii. Table of contents

- A. Round-trip time and frequency spacing
- B. Recurrence of the fields
- C. Energy transport

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., sections 8.1 and 8.6 (conducting surfaces
  and resonant cavities). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open Space ContDiff ElectromagneticPotential
open scoped InnerProductSpace

variable {d : ℕ} (C : PlaneParallelCavity d)

/-!

## A. Round-trip time and frequency spacing

-/

/-- The time for light travelling at speed `c` along the cavity normal to go from one mirror
to the other and back. -/
noncomputable def roundTripTime (c : SpeedOfLight) : ℝ := 2 * C.length / c

lemma roundTripTime_def (c : SpeedOfLight) : C.roundTripTime c = 2 * C.length / c := rfl

/-- The round-trip time of the cavity is positive. -/
lemma roundTripTime_pos (c : SpeedOfLight) : 0 < C.roundTripTime c :=
  div_pos (mul_pos two_pos C.length_pos) c.val_pos

/-- Light travels twice the cavity length in one round trip. -/
lemma mul_roundTripTime (c : SpeedOfLight) : c * C.roundTripTime c = 2 * C.length := by
  rw [roundTripTime_def, mul_div_cancel₀ _ c.val_ne_zero]

/-- The free spectral range of the cavity is the reciprocal of its round-trip time. -/
lemma resonantFrequency_succ_sub_resonantFrequency_eq_inv_roundTripTime (c : SpeedOfLight)
    (m : ℕ) : C.resonantFrequency c (m + 1) - C.resonantFrequency c m =
      (C.roundTripTime c)⁻¹ := by
  rw [resonantFrequency_succ_sub_resonantFrequency, roundTripTime_def, inv_div]

/-- The longitudinal mode index counts the cycles completed in one round trip. -/
lemma resonantFrequency_mul_roundTripTime (c : SpeedOfLight) (m : ℕ) :
    C.resonantFrequency c m * C.roundTripTime c = m := by
  have := C.length_pos.ne'
  rw [resonantFrequency_def, div_mul_eq_mul_div, mul_assoc, mul_roundTripTime]
  field_simp

/-!

## B. Recurrence of the fields

-/

variable {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    (P : A.IsPlaneWave 𝓕 C.mirror.normal)

variable (hA : ContDiff ℝ ∞ A) (hM : IsExtrema 𝓕 A 0)
    (h : C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c))

include P hA hM h

/-- The incident electric field repeats after one round trip when a normally incident
wave and its image together satisfy both cavity boundary conditions. -/
lemma electricField_roundTripTime (t : Time) (x : Space d) :
    A.electricField 𝓕.c (C.roundTripTime 𝓕.c +ᵥ t) x = A.electricField 𝓕.c t x := by
  have hp := (C.satisfiesBoundaryCondition_add_imagePotential_iff P hA hM).mp h
  rw [P.electricField_eq_electricFunction, P.electricField_eq_electricFunction,
    Time.vadd_val, mul_add, mul_roundTripTime, add_comm (2 * C.length), ← sub_sub]
  exact hp.sub_eq _

/-- The incident magnetic field repeats after one round trip when a normally incident
wave and its image together satisfy both cavity boundary conditions. -/
lemma magneticFieldMatrix_roundTripTime (t : Time) (x : Space d) :
    A.magneticFieldMatrix 𝓕.c (C.roundTripTime 𝓕.c +ᵥ t) x = A.magneticFieldMatrix 𝓕.c t x := by
  funext ⟨i, j⟩
  obtain ⟨_, hB⟩ := P.magneticFieldMatrix_eq_propogator_cross_electricField
    (hA.of_le ENat.LEInfty.out) i j
  rw [hB, hB t, C.electricField_roundTripTime P hA hM h]

/-- The total electric field repeats after one round trip when a normally incident
wave and its image together satisfy both cavity boundary conditions. -/
lemma electricField_add_imagePotential_roundTripTime (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).electricField 𝓕.c (C.roundTripTime 𝓕.c +ᵥ t) x =
      (A + C.mirror.imagePotential A).electricField 𝓕.c t x := by
  have hd := hA.differentiable (by simp)
  rw [C.mirror.electricField_add_imagePotential hd, C.mirror.electricField_add_imagePotential hd,
    C.electricField_roundTripTime P hA hM h, C.electricField_roundTripTime P hA hM h]

/-- The total magnetic field repeats after one round trip when a normally incident
wave and its image together satisfy both cavity boundary conditions. -/
lemma magneticFieldMatrix_add_imagePotential_roundTripTime (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).magneticFieldMatrix 𝓕.c (C.roundTripTime 𝓕.c +ᵥ t) x =
      (A + C.mirror.imagePotential A).magneticFieldMatrix 𝓕.c t x := by
  have hd := hA.differentiable (by simp)
  rw [magneticFieldMatrix_add hd (C.mirror.imagePotential_differentiable hd)]
  funext ⟨i, j⟩
  simp only [Pi.add_apply, C.mirror.magneticFieldMatrix_imagePotential hd,
    C.magneticFieldMatrix_roundTripTime P hA hM h]

/-!

## C. Energy transport

-/

/-- The total energy density repeats after one round trip when a normally incident
wave and its image together satisfy both cavity boundary conditions. -/
lemma energyDensity_add_imagePotential_roundTripTime (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).energyDensity 𝓕 (C.roundTripTime 𝓕.c +ᵥ t) x =
      (A + C.mirror.imagePotential A).energyDensity 𝓕 t x := by
  simp only [energyDensity_def, C.electricField_add_imagePotential_roundTripTime P hA hM h,
    C.magneticFieldMatrix_add_imagePotential_roundTripTime P hA hM h]

/-- The total energy flux repeats after one round trip when a normally incident
wave and its image together satisfy both cavity boundary conditions. -/
lemma poyntingVector_add_imagePotential_roundTripTime (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).poyntingVector 𝓕 (C.roundTripTime 𝓕.c +ᵥ t) x =
      (A + C.mirror.imagePotential A).poyntingVector 𝓕 t x := by
  ext i
  simp only [poyntingVector_apply, C.electricField_add_imagePotential_roundTripTime P hA hM h,
    C.magneticFieldMatrix_add_imagePotential_roundTripTime P hA hM h]

end Electromagnetism.PlaneParallelCavity
