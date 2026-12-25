/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
/-!

# The reflection in a plane mirror as a Lorentz transformation

## i. Overview

The reflection in a plane mirror leaves time unchanged and keeps distances in space. So it keeps
the spacetime interval, and is a Lorentz transformation of spacetime. It reverses the orientation
of space, so it is an improper Lorentz transformation.

In this module we define this Lorentz transformation and show how it acts on events. This lets
Physlib's results on Lorentz transformations of the electromagnetic potential be used for mirror
images, as in `PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ImagePotential`.

## ii. Key results

- `PlaneMirror.lorentzReflection` : the reflection in the mirror as a Lorentz transformation.
- `PlaneMirror.lorentzReflection_smul` : this Lorentz transformation keeps the time of an event
  and takes its point of space to the mirror image.

## iii. Table of contents

- A. The reflection as a Lorentz transformation
- B. The action on events

## iv. References

* Wikipedia, Lorentz group, section "Basic properties", subsection "Connected components", the
  improper Lorentz transformations, which reverse the orientation of space.
  <https://en.wikipedia.org/wiki/Lorentz_group#Connected_components>. [ref: wikipedia_lorentz_group]

-/

@[expose] public section

open Space

namespace Electromagnetism.PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-!

## A. The reflection as a Lorentz transformation

-/

/-- The reflection in the mirror as a Lorentz transformation. It leaves the time coordinate
unchanged and reflects space in the mirror. Its spatial block is the matrix of `reflect` in the
standard basis of space. -/
noncomputable def lorentzReflection : LorentzGroup d where
  val := Matrix.fromBlocks 1 0 0
    (LinearMap.toMatrix basis.toBasis basis.toBasis M.reflect.toLinearMap)
  property := by
    rw [LorentzGroup.mem_iff_dual_mul_self]
    have h := M.reflect.toMatrix_mem_unitaryGroup basis basis
    rw [← Matrix.orthogonalGroup, Matrix.mem_orthogonalGroup_iff'] at h
    simp [minkowskiMatrix.dual, minkowskiMatrix.as_block, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, h]

/-- As a Lorentz transformation, the reflection in the mirror leaves the time coordinate
unchanged. -/
@[simp]
lemma lorentzReflection_inl_inl : M.lorentzReflection.1 (Sum.inl 0) (Sum.inl 0) = 1 := by
  simp [lorentzReflection]

/-- As a Lorentz transformation, the reflection in the mirror does not mix the space coordinates
into the time coordinate. -/
@[simp]
lemma lorentzReflection_inl_inr (j : Fin d) :
    M.lorentzReflection.1 (Sum.inl 0) (Sum.inr j) = 0 := by
  simp [lorentzReflection]

/-- As a Lorentz transformation, the reflection in the mirror does not mix the time coordinate
into the space coordinates. -/
@[simp]
lemma lorentzReflection_inr_inl (i : Fin d) :
    M.lorentzReflection.1 (Sum.inr i) (Sum.inl 0) = 0 := by
  simp [lorentzReflection]

/-- As a Lorentz transformation, the reflection in the mirror has as its spatial entries the
coordinates of the mirror images of the basis vectors of space. -/
@[simp]
lemma lorentzReflection_inr_inr (i j : Fin d) :
    M.lorentzReflection.1 (Sum.inr i) (Sum.inr j) = M.reflect (basis j) i := by
  simp [lorentzReflection, LinearMap.toMatrix_apply, basis_repr_apply]

/-!

## B. The action on events

-/

/-- As a Lorentz transformation, the reflection in the mirror takes the event at time `t` and
point `x` to the event at the same time and the mirror image of `x`. -/
lemma lorentzReflection_smul (c : SpeedOfLight) (t : Time) (x : Space d) :
    M.lorentzReflection • (SpaceTime.toTimeAndSpace c).symm (t, x) =
      (SpaceTime.toTimeAndSpace c).symm (t, M.reflect x) := by
  ext μ
  rw [Lorentz.Vector.smul_eq_sum]
  match μ with
  | Sum.inl 0 => simp [Fintype.sum_sum_type]
  | Sum.inr i =>
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, lorentzReflection_inr_inl, lorentzReflection_inr_inr, zero_mul,
      zero_add, SpaceTime.toTimeAndSpace_symm_apply_inr, M.reflect_apply_eq_sum x i]

/-- The inverse of the reflection in the mirror, as a Lorentz transformation, also takes the
event at time `t` and point `x` to the event at the same time and the mirror image of `x`. -/
lemma lorentzReflection_inv_smul (c : SpeedOfLight) (t : Time) (x : Space d) :
    M.lorentzReflection⁻¹ • (SpaceTime.toTimeAndSpace c).symm (t, x) =
      (SpaceTime.toTimeAndSpace c).symm (t, M.reflect x) := by
  rw [inv_smul_eq_iff, lorentzReflection_smul, reflect_reflect]

end Electromagnetism.PlaneMirror
