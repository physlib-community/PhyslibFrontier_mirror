/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Rotations
public import Physlib.Relativity.SL2C.CayleyKlein
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
/-!

# Rotations do not mix time and space

## i. Overview

Physlib's `LorentzGroup.Rotations d` are the proper Lorentz transformations that fix the time
direction. In this module we show that their matrices do not mix time and space: the entries
between the time row or column and a spatial row or column vanish. So a rotation does not change
the time component of a Lorentz vector, and it acts on the spatial part by the spatial block of its
matrix. For a four-momentum, this means a rotation does not change the energy, and it rotates the
momentum. The spatial block keeps the length of every spatial vector, and its rows are
orthonormal. A rotation also commutes with parity `LorentzGroup.parity`, which reverses the spatial
components. Reversing the momentum and then rotating it gives the same as rotating first. This is
why parity and time reversal commute with rotations on one-particle states.

In `3 + 1` dimensions a rotation can also turn the z axis into any direction. So every Lorentz
vector is a rotation of the vector with the same time component and with spatial part of the same
length along the z axis.

These facts are used for the momentum orbits and the little groups of Wigner's classification of
the particles.

## ii. Key results

- `LorentzGroup.rotation_val_inr_inl` : a rotation does not move the time direction into space.
- `LorentzGroup.rotation_val_inl_inr` : a rotation does not move a spatial direction into time.
- `LorentzGroup.rotation_mul_parity` : a rotation commutes with parity.
- `LorentzGroup.rotation_smul_parity_smul` : rotating the parity transform of a Lorentz vector
  gives the parity transform of the rotated vector.
- `LorentzGroup.rotation_smul_basis_inr` : a rotation sends each spatial basis vector to a
  combination of spatial basis vectors.
- `LorentzGroup.timeComponent_rotation_smul` : a rotation does not change the time component.
- `LorentzGroup.spatialPart_rotation_smul` : a rotation acts on the spatial part by the spatial
  block of its matrix.
- `LorentzGroup.sum_sq_sum_rotation_val_mul` : that spatial block does not change the length of a
  spatial vector.
- `LorentzGroup.norm_spatialPart_rotation_smul` : a rotation does not change the length of the
  spatial part.
- `LorentzGroup.rotation_smul_apply_inr_div_norm_spatialPart` : a rotation turns the direction of
  motion of a four-momentum.
- `LorentzGroup.sum_rotation_val_mul_rotation_val` : the spatial rows of its matrix are
  orthonormal.
- `LorentzGroup.exists_rotation_smul_eq` : in `3 + 1` dimensions, every Lorentz vector is a
  rotation of one with its spatial part along the z axis.

## iii. Table of contents

- A. The matrix of a rotation
- B. The time component and the spatial part
- C. Rotating the z axis

## iv. References

* Wikipedia contributors, Four-vector, subsection Pure rotations about an arbitrary axis (a
  rotation leaves the time component unchanged and rotates the spatial components).
  <https://en.wikipedia.org/wiki/Four-vector#Pure_rotations_about_an_arbitrary_axis>.
  [ref: wikipedia_four_vector]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups (the rotations are the Lorentz
  transformations that fix the four-momentum of a massive particle at rest).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 192. The little group of a timelike momentum contains all
  rotations of space.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/192>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197, the representations of the group of rotations of space.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace LorentzGroup

variable {d : ℕ}

/-!

## A. The matrix of a rotation

-/

/-- A rotation does not move the time direction into space: the entry of its matrix in a spatial
row and the time column vanishes. -/
lemma rotation_val_inr_inl (R : Rotations d) (i : Fin d) : R.1.1 (Sum.inr i) (Sum.inl 0) = 0 := by
  rw [← toVector_apply, toVector_rotation, Lorentz.Vector.basis_apply]
  simp

/-- A rotation does not move a spatial direction into time: the entry of its matrix in the time
row and a spatial column vanishes. -/
lemma rotation_val_inl_inr (R : Rotations d) (i : Fin d) : R.1.1 (Sum.inl 0) (Sum.inr i) = 0 := by
  simpa [transpose_val] using
    rotation_val_inr_inl ⟨transpose R.1, (transpose_mem_rotations R.1).mpr R.2⟩ i

/-- A rotation commutes with parity, the Lorentz transformation reversing the spatial axes. -/
lemma rotation_mul_parity (R : Rotations d) : R.1 * (parity : LorentzGroup d) = parity * R.1 := by
  refine Subtype.ext ?_
  rw [lorentzGroupIsGroup_mul_coe, lorentzGroupIsGroup_mul_coe, val_parity,
    minkowskiMatrix.as_diagonal]
  ext μ ν
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases μ with μ | μ <;> rcases ν with ν | ν
  · simp
  · obtain rfl : μ = 0 := Subsingleton.elim _ _
    simp [rotation_val_inl_inr]
  · obtain rfl : ν = 0 := Subsingleton.elim _ _
    simp [rotation_val_inr_inl]
  · simp

/-- Rotating the parity transform of a Lorentz vector gives the parity transform of the rotated
vector. -/
lemma rotation_smul_parity_smul (R : Rotations d) (v : Lorentz.Vector d) :
    R.1 • (parity : LorentzGroup d) • v = (parity : LorentzGroup d) • R.1 • v := by
  rw [smul_smul, smul_smul, rotation_mul_parity]

/-- A rotation sends the spatial basis vector `basis (Sum.inr j)` to a combination of spatial
basis vectors. The coefficients are the column `j` of the spatial block of its matrix. -/
lemma rotation_smul_basis_inr (R : Rotations d) (j : Fin d) :
    R.1 • Lorentz.Vector.basis (Sum.inr j) =
      ∑ i, R.1.1 (Sum.inr i) (Sum.inr j) • Lorentz.Vector.basis (Sum.inr i) := by
  rw [Lorentz.Vector.smul_basis, Fintype.sum_sum_type]
  simp [rotation_val_inl_inr]

/-!

## B. The time component and the spatial part

-/

/-- A rotation does not change the time component of a Lorentz vector. For a four-momentum, the
energy is the same after the rotation. -/
lemma timeComponent_rotation_smul (R : Rotations d) (p : Lorentz.Vector d) :
    (R.1 • p).timeComponent = p.timeComponent := by
  rw [Lorentz.Vector.timeComponent, Lorentz.Vector.smul_eq_sum, Fintype.sum_sum_type]
  simp [rotation_val_inl_inr, ((mem_rotations_iff R.1).mp R.2).1]

/-- A rotation acts on the spatial part of a Lorentz vector by the spatial block of its matrix.
The time component plays no role. For a four-momentum, the new momentum is the rotation matrix
times the old one. -/
lemma spatialPart_rotation_smul (R : Rotations d) (p : Lorentz.Vector d) (i : Fin d) :
    (R.1 • p).spatialPart i = ∑ j, R.1.1 (Sum.inr i) (Sum.inr j) * p.spatialPart j := by
  rw [Lorentz.Vector.spatialPart_apply_eq_toCoord, Lorentz.Vector.smul_eq_sum,
    Fintype.sum_sum_type]
  simp [rotation_val_inr_inl]

open Matrix in
/-- A rotation does not change the length of a spatial vector. Turn the vector `u` by the spatial
block of the rotation. The sum of the squares of its components stays the same. -/
lemma sum_sq_sum_rotation_val_mul (R : Rotations d) (u : Fin d → ℝ) :
    ∑ i, (∑ j, R.1.1 (Sum.inr i) (Sum.inr j) * u j) ^ 2 = ∑ i, u i ^ 2 := by
  set M := (ofSpecialOrthogonal.symm R).1
  have hM : Mᵀ * M = 1 :=
    (mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp
      (mem_specialOrthogonalGroup_iff.mp (ofSpecialOrthogonal.symm R).2).1
  have key : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec, dotProduct_comm]
  simp only [dotProduct, mulVec, sq] at key ⊢
  exact key

/-- A rotation does not change the length of the spatial part of a Lorentz vector. -/
lemma norm_spatialPart_rotation_smul (R : Rotations d) (p : Lorentz.Vector d) :
    ‖(R.1 • p).spatialPart‖ = ‖p.spatialPart‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans
    (sum_sq_sum_rotation_val_mul R fun j => p.spatialPart j))
  exact congrArg (· ^ 2) (spatialPart_rotation_smul R p i)

/-- The direction of motion of a rotated four-momentum is the rotation of its original direction of
motion. -/
lemma rotation_smul_apply_inr_div_norm_spatialPart (R : Rotations d) (p : Lorentz.Vector d)
    (j : Fin d) :
    (R.1 • p) (Sum.inr j) / ‖(R.1 • p).spatialPart‖ =
      ∑ i, R.1.1 (Sum.inr j) (Sum.inr i) * (p (Sum.inr i) / ‖p.spatialPart‖) := by
  rw [norm_spatialPart_rotation_smul, ← Lorentz.Vector.spatialPart_apply_eq_toCoord,
    spatialPart_rotation_smul, Finset.sum_div]
  simp only [mul_div_assoc]

open Matrix in
/-- The spatial rows of the matrix of a rotation are orthonormal. -/
lemma sum_rotation_val_mul_rotation_val (R : Rotations d) (l i : Fin d) :
    ∑ j, R.1.1 (Sum.inr l) (Sum.inr j) * R.1.1 (Sum.inr i) (Sum.inr j) =
      if l = i then 1 else 0 := by
  have hM : (ofSpecialOrthogonal.symm R).1 * (ofSpecialOrthogonal.symm R).1ᵀ = 1 :=
    (mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp
      (mem_specialOrthogonalGroup_iff.mp (ofSpecialOrthogonal.symm R).2).1
  have h := congrFun (congrFun hM l) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-!

## C. Rotating the z axis

-/

open Lorentz.Vector in
/-- In `3 + 1` dimensions, every Lorentz vector `p` is a rotation of the vector with the same time
component and with spatial part `‖p.spatialPart‖` along the z axis (axis `2`). For a
four-momentum, a rotation sets the direction of motion, while the energy and the size of the
momentum stay the same. -/
lemma exists_rotation_smul_eq (p : Lorentz.Vector 3) :
    ∃ R : Rotations 3, R.1 • (p.timeComponent • basis (Sum.inl 0) +
      ‖p.spatialPart‖ • basis (Sum.inr 2)) = p := by
  obtain ⟨n, hn, hp⟩ := exists_norm_eq_one_and_spatialPart_eq_smul p
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn
    simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_eq_abs, sq_abs, one_pow] at h
    rwa [Fin.sum_univ_three] at h
  obtain ⟨a, b, h, hab⟩ := Lorentz.SL2C.exists_cayleyKleinRotation_apply_two n hn'
  refine ⟨Lorentz.SL2C.cayleyKleinRotation a b h, ?_⟩
  ext μ
  rw [smul_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_three]
  rcases μ with μ | i
  · rw [Fin.fin_one_eq_zero μ]
    simp [rotation_val_inl_inr, ((mem_rotations_iff _).mp
      (Lorentz.SL2C.cayleyKleinRotation a b h).2).1, timeComponent]
  · have hi := congrArg (fun x => x i) hp
    simp only [PiLp.smul_apply, smul_eq_mul] at hi
    simp [rotation_val_inr_inl, hab, basis_apply, hi, mul_comm]

end LorentzGroup
