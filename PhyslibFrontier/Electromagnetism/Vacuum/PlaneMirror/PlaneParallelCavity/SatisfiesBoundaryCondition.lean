/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.NormalX
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.StandingWave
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

## ii. Key results

- `PlaneParallelCavity.SatisfiesBoundaryCondition` : the boundary conditions on an electric field
  at the two mirrors.
- `PlaneParallelCavity.standingWaveX_satisfiesBoundaryCondition_iff` : a standing wave fits into
  the cavity exactly when `k * L = m * π` for an integer `m`.

## iii. Table of contents

- A. The boundary conditions at the two mirrors
- B. The standing waves which fit into the cavity

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.1 (fields at the surface of a
  perfect conductor) and section 8.7 (resonant cavities: standing waves between two conducting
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

end PlaneParallelCavity

end Electromagnetism
