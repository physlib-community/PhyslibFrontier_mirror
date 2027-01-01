/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.NormalX
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.StandingWave.Basic
/-!

# The boundary conditions of a plane-parallel cavity

## i. Overview

On the surface of a perfect conductor the electric field has no component along the surface. In a
plane-parallel cavity this must hold on both mirrors. In this module we define this condition.

We then find which standing waves fit into the cavity `PlaneParallelCavity.normalX`, whose mirrors
are the planes `x 0 = -L` and `x 0 = 0`. Here `L` is the length of the cavity and `x 0` the
`x`-coordinate of a point `x`. The standing wave `PlaneMirror.standingWaveX` already meets the
condition on the mirror `x 0 = 0`. It meets the condition on the second mirror exactly when its
wave number `k` satisfies `k * L = m * π` for an integer `m`. A whole number of half wavelengths
then fits between the mirrors.

For arbitrary incident vacuum plane waves we characterize the profiles that meet
both boundary conditions when superposed with their mirror images.

## ii. Key results

- `PlaneParallelCavity.SatisfiesBoundaryCondition` : the boundary conditions on an electric field
  at the two mirrors.
- `PlaneParallelCavity.standingWaveX_satisfiesBoundaryCondition_iff` : a standing wave fits into
  the cavity exactly when `k * L = m * π` for an integer `m`.
- `PlaneParallelCavity.satisfiesBoundaryCondition_add_imagePotential_iff` : the period condition
  on the normally incident profile.

## iii. Table of contents

- A. The boundary conditions at the two mirrors
- B. The standing waves which fit into the cavity
- C. The incident profile at the second mirror

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.1 (fields at the surface of a
  perfect conductor) and section 8.6 (resonant cavities: standing waves between two conducting
  end faces, with `k d = p π` for end faces a distance `d` apart). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ElectromagneticPotential PlaneMirror
open scoped InnerProductSpace

namespace PlaneParallelCavity

variable {d : ℕ}

/-!

## A. The boundary conditions at the two mirrors

-/

/-- The boundary conditions of a cavity with perfectly conducting mirrors. At all times, the
electric field on each of the two mirrors has no component along the mirror. -/
def SatisfiesBoundaryCondition (C : PlaneParallelCavity d)
    (E : Time → Space d → EuclideanSpace ℝ (Fin d)) : Prop :=
  C.mirror.SatisfiesBoundaryCondition E ∧
    ∀ t, ∀ x ∈ C.secondPlane, ∀ v ∈ C.mirror.plane, ⟪E t x, basis.repr v⟫_ℝ = 0

/-- Adding two electric fields with vanishing tangential components at both cavity mirrors
preserves that property. -/
lemma SatisfiesBoundaryCondition.add {C : PlaneParallelCavity d}
    {E F : Time → Space d → EuclideanSpace ℝ (Fin d)}
    (hE : C.SatisfiesBoundaryCondition E) (hF : C.SatisfiesBoundaryCondition F) :
    C.SatisfiesBoundaryCondition (E + F) := by
  constructor <;> intro t x hx v hv
  · rw [Pi.add_apply, Pi.add_apply, inner_add_left, hE.1 t x hx v hv, hF.1 t x hx v hv, add_zero]
  · rw [Pi.add_apply, Pi.add_apply, inner_add_left, hE.2 t x hx v hv, hF.2 t x hx v hv, add_zero]

/-!

## B. The standing waves which fit into the cavity

-/

/-- A standing wave of wave number `k`, whose amplitudes `E₀` are not all zero, meets the boundary
conditions of the cavity of length `L` exactly when `k * L = m * π` for an integer `m`. Then `|m|`
half wavelengths fit between the mirrors. -/
lemma standingWaveX_satisfiesBoundaryCondition_iff (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    {E₀ : Fin d → ℝ} (hE₀ : E₀ ≠ 0) (φ : Fin d → ℝ) {L : ℝ} (hL : 0 < L) :
    (normalX L hL).SatisfiesBoundaryCondition ((standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c) ↔
      ∃ m : ℤ, k * L = m * Real.pi := by
  have hneg (x : Space d.succ) (hx : x 0 = -L) :
      (∃ m : ℤ, k * x 0 = m * Real.pi) ↔ ∃ m : ℤ, k * L = m * Real.pi := by
    rw [hx, ← (Equiv.neg ℤ).exists_congr_right]
    simp [neg_mul]
  constructor
  · rintro ⟨-, h⟩
    have hx : (-L • basis 0 : Space d.succ) 0 = -L := by simp
    refine (hneg _ hx).mp ((standingWaveX_electricField_eq_zero_iff 𝓕 hk hE₀ φ _).mp fun t => ?_)
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [standingWaveX_electricField_zero, PiLp.zero_apply]
    · have hi := h t _ ((mem_normalX_secondPlane_iff hL).mpr hx) (basis i.succ)
        ((mem_plane_iff _).mpr (by simp [normalX_mirror, normalX_normal_unit, basis_apply]))
      simpa [EuclideanSpace.inner_single_right] using hi
  · refine fun h => ⟨standingWaveX_satisfiesBoundaryCondition 𝓕 k E₀ φ, fun t x hx v _ => ?_⟩
    rw [(standingWaveX_electricField_eq_zero_iff 𝓕 hk hE₀ φ x).mpr
      ((hneg x ((mem_normalX_secondPlane_iff hL).mp hx)).mpr h) t, inner_zero_left]

/-!

## C. The incident profile at the second mirror

-/

open ContDiff

variable (C : PlaneParallelCavity d) {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : A.IsPlaneWave 𝓕 s)

/-- At the second mirror each tangential electric component of a plane wave plus its image
is a profile difference across twice the cavity length projected along propagation. -/
lemma inner_electricField_add_imagePotential_eq_sub (hA : Differentiable ℝ A)
    (t : Time) {x v : Space d} (hx : x ∈ C.secondPlane) (hv : v ∈ C.mirror.plane) :
    ⟪(A + C.mirror.imagePotential A).electricField 𝓕.c t x, basis.repr v⟫_ℝ =
      ⟪P.electricFunction (⟪x, s.unit⟫_ℝ - 𝓕.c * t), basis.repr v⟫_ℝ -
      ⟪P.electricFunction (⟪x, s.unit⟫_ℝ - 𝓕.c * t +
        2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ), basis.repr v⟫_ℝ := by
  rw [C.mirror.electricField_add_imagePotential hA, inner_sub_left,
    C.mirror.inner_reflectField_of_mem_plane hv, P.electricField_eq_electricFunction,
    P.electricField_eq_electricFunction, C.mirror.reflect_apply, inner_sub_left,
    real_inner_smul_left, C.mem_secondPlane_iff.mp hx, real_inner_comm C.mirror.normal.unit,
    mul_neg, neg_mul, sub_neg_eq_add, add_sub_right_comm]

/-- A plane wave plus its image satisfies both mirror conditions exactly when every
incident tangential component repeats after twice the cavity length projected along the
direction of propagation. -/
lemma satisfiesBoundaryCondition_add_imagePotential_iff_periodic_inner
    (hA : Differentiable ℝ A) :
    C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c) ↔
      ∀ v ∈ C.mirror.plane, Function.Periodic (fun u => ⟪P.electricFunction u, basis.repr v⟫_ℝ)
        (2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ) := by
  constructor
  · intro h v hv u
    let x := -C.length • C.mirror.normal.unit
    have hx : x ∈ C.secondPlane := by
      simp only [x, mem_secondPlane_iff, real_inner_smul_left, real_inner_self_eq_norm_sq,
        C.mirror.normal.norm, one_pow, mul_one]
    have he := h.2 ⟨(⟪x, s.unit⟫_ℝ - u) / 𝓕.c⟩ x hx v hv
    rw [C.inner_electricField_add_imagePotential_eq_sub P hA _ hx hv,
      mul_div_cancel₀ _ 𝓕.c.val_ne_zero, sub_sub_cancel] at he
    exact (sub_eq_zero.mp he).symm
  · intro hp
    refine ⟨C.mirror.satisfiesBoundaryCondition_add_imagePotential hA, ?_⟩
    intro t x hx v hv
    rw [C.inner_electricField_add_imagePotential_eq_sub P hA t hx hv]
    exact sub_eq_zero.mpr (hp v hv _).symm

/-- A vacuum plane wave plus its image satisfies both mirror conditions exactly when
twice the signed projection of the cavity length along the direction of propagation is a
period of the electric profile. -/
lemma satisfiesBoundaryCondition_add_imagePotential_iff_periodic (hA : ContDiff ℝ ∞ A)
    (hM : IsExtrema 𝓕 A 0) :
    C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c) ↔
      Function.Periodic P.electricFunction (2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ) := by
  rw [C.satisfiesBoundaryCondition_add_imagePotential_iff_periodic_inner P
    (hA.differentiable (by simp))]
  constructor
  · intro hp u
    by_cases hg : ⟪s.unit, C.mirror.normal.unit⟫_ℝ = 0
    · simp [hg]
    let w := u + 2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ
    have he (v : Space d) (E : EuclideanSpace ℝ (Fin d)) :
        ⟪v, basis.repr.symm E⟫_ℝ = ⟪E, basis.repr v⟫_ℝ := by
      rw [← basis_repr_inner_eq, real_inner_comm]
    have hs := C.mirror.sub_eq_inner_smul_normal
      (x := basis.repr.symm (P.electricFunction w))
      (y := basis.repr.symm (P.electricFunction u)) fun v hv => by
        rw [he, he]
        exact hp v hv u
    have ht := congrArg (fun z => ⟪s.unit, z⟫_ℝ) hs
    rw [real_inner_smul_right, inner_sub_right, he, he, P.inner_electricFunction_eq hA hM w u,
      sub_self] at ht
    rw [(mul_eq_zero.mp ht.symm).resolve_right hg, zero_smul] at hs
    exact basis.repr.symm.injective (sub_eq_zero.mp hs)
  · intro hp v _ u
    exact congrArg (fun E => ⟪E, basis.repr v⟫_ℝ) (hp u)

variable (P : A.IsPlaneWave 𝓕 C.mirror.normal)

/-- At the second mirror the tangential electric field of a normally incident wave plus its
image is the difference of incident components sampled two cavity lengths apart. -/
lemma inner_electricField_add_imagePotential_of_mem_secondPlane (hA : Differentiable ℝ A)
    (t : Time) {x v : Space d} (hx : x ∈ C.secondPlane) (hv : v ∈ C.mirror.plane) :
    ⟪(A + C.mirror.imagePotential A).electricField 𝓕.c t x, basis.repr v⟫_ℝ =
      ⟪P.electricFunction (-C.length - 𝓕.c * t), basis.repr v⟫_ℝ -
      ⟪P.electricFunction (-C.length - 𝓕.c * t + 2 * C.length), basis.repr v⟫_ℝ := by
  simpa only [C.mem_secondPlane_iff.mp hx, real_inner_self_eq_norm_sq, C.mirror.normal.norm,
    one_pow, mul_one] using C.inner_electricField_add_imagePotential_eq_sub P hA t hx hv

/-- When a normally incident wave and its mirror image together satisfy both cavity boundary
conditions, each tangential component of the incident electric field profile repeats after
two cavity lengths. -/
lemma periodic_inner_electricFunction (hA : Differentiable ℝ A)
    (h : C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c))
    {v : Space d} (hv : v ∈ C.mirror.plane) :
    Function.Periodic (fun u => ⟪P.electricFunction u, basis.repr v⟫_ℝ) (2 * C.length) := by
  simpa only [real_inner_self_eq_norm_sq, C.mirror.normal.norm, one_pow, mul_one] using
    (C.satisfiesBoundaryCondition_add_imagePotential_iff_periodic_inner P hA).mp h v hv

/-- A normally incident vacuum plane wave plus its image meets both mirror conditions exactly
when twice the cavity length is a period of the incident electric field profile. -/
lemma satisfiesBoundaryCondition_add_imagePotential_iff (hA : ContDiff ℝ ∞ A)
    (hM : IsExtrema 𝓕 A 0) :
    C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c) ↔
      Function.Periodic P.electricFunction (2 * C.length) := by
  simpa only [real_inner_self_eq_norm_sq, C.mirror.normal.norm, one_pow, mul_one] using
    C.satisfiesBoundaryCondition_add_imagePotential_iff_periodic P hA hM

end PlaneParallelCavity

end Electromagnetism
