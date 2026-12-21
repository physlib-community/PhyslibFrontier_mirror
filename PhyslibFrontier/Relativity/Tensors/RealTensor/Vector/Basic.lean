/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# Time and space components of Lorentz vectors

## i. Overview

Physlib splits a Lorentz vector into its time component and its spatial part. In this module we
show how the two parts behave when vectors are added, subtracted and rescaled.

We then compute the spatial part of the unit vectors. It is zero for the unit vector in the time
direction. For the unit vector along an axis of space, it is the unit vector along this axis. With
at least one dimension of space, we also write the spatial part of any Lorentz vector as its length
times a unit vector.

Finally we build the Lorentz vector with a given time component and spatial part.

## ii. Key results

- `Lorentz.Vector.timeComponent_add`, `Lorentz.Vector.spatialPart_add` : the parts of a sum.
- `Lorentz.Vector.spatialPart_basis_inr` : the spatial part of the unit vector along an axis of
  space.
- `Lorentz.Vector.exists_norm_eq_one_and_spatialPart_eq_smul` : with at least one dimension of
  space, the spatial part is its length times a unit vector.
- `Lorentz.Vector.ofTimeSpace` : the Lorentz vector with a given time component and spatial part.

## iii. Table of contents

- A. The time component
- B. The spatial part
- C. The vector with given components

## iv. References

* None.

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The time component

-/

/-- The time component of a sum of Lorentz vectors. -/
lemma timeComponent_add (v w : Vector d) :
    (v + w).timeComponent = v.timeComponent + w.timeComponent := apply_add v w _

/-- The time component of a difference of Lorentz vectors. -/
lemma timeComponent_sub (v w : Vector d) :
    (v - w).timeComponent = v.timeComponent - w.timeComponent := apply_sub v w _

/-- The time component of a rescaled Lorentz vector. -/
lemma timeComponent_smul (c : ℝ) (v : Vector d) :
    (c • v).timeComponent = c * v.timeComponent := apply_smul c v _

/-!

## B. The spatial part

-/

/-- The spatial part of a sum of Lorentz vectors. -/
lemma spatialPart_add (v w : Vector d) :
    (v + w).spatialPart = v.spatialPart + w.spatialPart := rfl

/-- The spatial part of a difference of Lorentz vectors. -/
lemma spatialPart_sub (v w : Vector d) :
    (v - w).spatialPart = v.spatialPart - w.spatialPart := rfl

/-- The spatial part of a rescaled Lorentz vector. -/
lemma spatialPart_smul (c : ℝ) (v : Vector d) :
    (c • v).spatialPart = c • v.spatialPart := rfl

/-- The unit vector in the time direction has no spatial part. -/
lemma spatialPart_basis_inl : (basis (Sum.inl 0) : Vector d).spatialPart = 0 := by
  ext i
  exact spatialPart_basis_sum_inl i

/-- The spatial part of the unit vector along an axis of space is the unit vector along this
axis. -/
lemma spatialPart_basis_inr (i : Fin d) :
    (basis (Sum.inr i) : Vector d).spatialPart = EuclideanSpace.single i 1 := by
  ext j
  rw [spatialPart_basis_sum_inr]
  simp [Finsupp.single_apply, eq_comm]

/-- The spatial part of a Lorentz vector is its length times a unit vector. This needs at least one
dimension of space. -/
lemma exists_norm_eq_one_and_spatialPart_eq_smul (v : Vector (d + 1)) :
    ∃ n : EuclideanSpace ℝ (Fin (d + 1)), ‖n‖ = 1 ∧ v.spatialPart = ‖v.spatialPart‖ • n := by
  by_cases h0 : v.spatialPart = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h0]⟩
  · exact ⟨‖v.spatialPart‖⁻¹ • v.spatialPart, norm_smul_inv_norm h0,
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr h0) _).symm⟩

/-!

## C. The vector with given components

-/

/-- The Lorentz vector with time component `t` and spatial part `x`. -/
def ofTimeSpace (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Vector d :=
  ⟨fun μ => Sum.elim (fun _ => t) (fun i => x i) μ⟩

@[simp]
lemma timeComponent_ofTimeSpace (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (ofTimeSpace t x).timeComponent = t := rfl

@[simp]
lemma spatialPart_ofTimeSpace (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (ofTimeSpace t x).spatialPart = x := rfl

end Vector

end Lorentz
