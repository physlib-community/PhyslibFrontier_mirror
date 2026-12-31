/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.DoubleReflection
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ResonantFrequency
/-!

# Profile periodicity and boundary conditions in a plane-parallel cavity

## i. Overview

The second mirror compares two values of the incident profile separated by twice the
projection of the cavity length along the direction of propagation. The boundary condition
only compares tangential components. In vacuum, Gauss's law fixes the remaining difference
unless propagation is parallel to the mirrors. At grazing incidence the shift itself vanishes.

For a harmonic profile this quantizes the normal component of the wave vector, not its
magnitude. We allow different phases in different components and either sign of incidence.
The grazing case admits order zero and need not give a nonzero superposition.

## ii. Key results

- `satisfiesBoundaryCondition_add_imagePotential_iff_reflectedElectricFieldAt` : double reflection.
- `satisfiesBoundaryCondition_add_imagePotential_iff_of_cos` : the allowed wave vectors.

## iii. Table of contents

- A. Double reflection
- B. Harmonic profiles

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., sections 8.1 (conducting surfaces)
  and 8.6 (resonant cavities). [ref: jackson1999classical]

-/

@[expose] public section

open Space Electromagnetism.ElectromagneticPotential ContDiff
open scoped InnerProductSpace

namespace Electromagnetism.PlaneParallelCavity

variable {d : ℕ} (C : PlaneParallelCavity d) {𝓕 : FreeSpace}
  {A : ElectromagneticPotential d} {s : Direction d} (P : A.IsPlaneWave 𝓕 s)

/-!

## A. Double reflection

-/

include P in
/-- For a vacuum plane wave the two mirror conditions on the wave plus its image are
equivalent to reproduction of the incident electric field after two reflections. -/
lemma satisfiesBoundaryCondition_add_imagePotential_iff_reflectedElectricFieldAt
    (hA : ContDiff ℝ ∞ A) (hM : IsExtrema 𝓕 A 0) :
    C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c) ↔
      C.mirror.reflectedElectricFieldAt (-C.length)
        (C.mirror.reflectedElectricFieldAt 0 (A.electricField 𝓕.c)) = A.electricField 𝓕.c := by
  constructor
  · intro h
    have hp := (C.satisfiesBoundaryCondition_add_imagePotential_iff_periodic P hA hM).mp h
    funext t x
    rw [C.mirror.reflectedElectricFieldAt_reflectedElectricFieldAt, zero_sub, neg_neg,
      P.electricField_eq_electricFunction, P.electricField_eq_electricFunction, inner_add_left,
      real_inner_smul_left, real_inner_comm s.unit C.mirror.normal.unit, add_sub_right_comm, hp]
  · intro h
    have he : (A + C.mirror.imagePotential A).electricField 𝓕.c =
        A.electricField 𝓕.c + C.mirror.reflectedElectricFieldAt 0 (A.electricField 𝓕.c) := by
      funext t x
      rw [C.mirror.electricField_add_imagePotential (hA.differentiable (by simp)),
        Pi.add_apply, Pi.add_apply, C.mirror.reflectedElectricFieldAt_apply,
        C.mirror.reflectAt_zero, sub_eq_add_neg]
    rw [he]
    exact C.satisfiesBoundaryCondition_of_reflectedElectricFieldAt_eq_self h

/-!

## B. Harmonic profiles

-/

open Real

/-- The sum of a vacuum plane wave of nonzero harmonic amplitude and its image
satisfies both mirror conditions exactly for an integer number of half cycles
of spatial phase along the cavity normal. -/
lemma satisfiesBoundaryCondition_add_imagePotential_iff_of_cos (hA : ContDiff ℝ ∞ A)
    (hM : IsExtrema 𝓕 A 0) {k : ℝ} (hk : k ≠ 0) {E₀ : Fin d → ℝ} (hE : E₀ ≠ 0)
    (φ : Fin d → ℝ) (hp : ∀ u i, P.electricFunction u i = E₀ i * cos (k * u + φ i)) :
    C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c) ↔
      ∃ m : ℤ, k * ⟪s.unit, C.mirror.normal.unit⟫_ℝ * C.length = m * π := by
  rw [C.satisfiesBoundaryCondition_add_imagePotential_iff_periodic P hA hM]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hE
    have he := congrArg (fun E => E i) (h (-φ i / k))
    dsimp only at he
    rw [hp, hp, mul_add, mul_div_cancel₀ _ hk, neg_add_cancel, cos_zero,
      add_right_comm, neg_add_cancel, zero_add] at he
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp (mul_left_cancel₀ hi he)
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩ u
    ext i
    rw [hp, hp, mul_add, add_right_comm, show k * (2 * C.length *
      ⟪s.unit, C.mirror.normal.unit⟫_ℝ) = m * (2 * π) by linarith, cos_add_int_mul_two_pi]

/-- A harmonic vacuum plane wave directed towards the first mirror and its image together
satisfy both boundary conditions exactly when the frequency times the cosine of the angle
of incidence equals a positive normal-incidence resonant frequency. -/
lemma satisfiesBoundaryCondition_add_imagePotential_iff_resonantFrequency
    (hA : ContDiff ℝ ∞ A) (hM : IsExtrema 𝓕 A 0)
    (hs : 0 < ⟪s.unit, C.mirror.normal.unit⟫_ℝ) {k : ℝ} (hk : 0 < k)
    {E₀ : Fin d → ℝ} (hE : E₀ ≠ 0) (φ : Fin d → ℝ)
    (hp : ∀ u i, P.electricFunction u i = E₀ i * cos (k * u + φ i)) :
    C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c) ↔
      ∃ m : ℕ, 0 < m ∧ k * 𝓕.c / (2 * π) * ⟪s.unit, C.mirror.normal.unit⟫_ℝ =
        C.resonantFrequency 𝓕.c m := by
  rw [C.satisfiesBoundaryCondition_add_imagePotential_iff_of_cos P hA hM hk.ne' hE φ hp]
  have hL := C.length_pos
  have hc := 𝓕.c.val_pos
  have he (m : ℕ) : k * 𝓕.c / (2 * π) * ⟪s.unit, C.mirror.normal.unit⟫_ℝ =
      C.resonantFrequency 𝓕.c m ↔ k * ⟪s.unit, C.mirror.normal.unit⟫_ℝ * C.length = m * π := by
    rw [resonantFrequency_def]
    field_simp
  constructor
  · rintro ⟨m, hm⟩
    have hm' : 0 < (m : ℝ) := by
      apply pos_of_mul_pos_left _ pi_pos.le
      rw [← hm]
      positivity
    have hm'' : 0 < m := by exact_mod_cast hm'
    refine ⟨m.toNat, by omega, (he _).mpr ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm''.le, hm]
  · rintro ⟨m, -, hm⟩
    exact ⟨m, by simpa using (he m).mp hm⟩

end Electromagnetism.PlaneParallelCavity
