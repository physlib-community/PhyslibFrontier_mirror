/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# Time and space components of Lorentz vectors

## i. Overview

Physlib splits a Lorentz vector into its time component and its spatial part. In this module we
show how the two parts behave when vectors are added, negated, subtracted and rescaled.

The time component of a Lorentz vector is at most its Euclidean norm. The squared Euclidean norm
is the square of the time component plus the squared length of the spatial part.

We then compute the spatial part of the unit vectors. It is zero for the unit vector in the time
direction. For the unit vector along an axis of space, it is the unit vector along this axis. A
nonzero spatial part divided by its length is a unit vector, its direction. With
at least one dimension of space, we also write the spatial part of any Lorentz vector as its length
times a unit vector.

We also compute the parts of Physlib's `ofTemporalComponent t` and `ofSpatialComponent x`. Their
sum is the Lorentz vector with time component `t` and spatial part `x`. A Lorentz vector is
zero exactly when all its components are.

## ii. Key results

- `Lorentz.Vector.timeComponent_add`, `Lorentz.Vector.spatialPart_add` : the parts of a sum.
- `Lorentz.Vector.timeComponent_le_norm` : the time component is at most the Euclidean norm.
- `Lorentz.Vector.norm_sq_eq_timeComponent_sq_add_norm_spatialPart_sq` : the squared Euclidean
  norm in terms of the time component and the spatial part.
- `Lorentz.Vector.spatialPart_basis_inr` : the spatial part of the unit vector along an axis of
  space.
- `Lorentz.Vector.sum_apply_inr_div_norm_spatialPart_sq` : the direction of a nonzero spatial part
  is a unit vector.
- `Lorentz.Vector.exists_norm_eq_one_and_spatialPart_eq_smul` : with at least one dimension of
  space, the spatial part is its length times a unit vector.
- `Lorentz.Vector.spatialPart_ofSpatialComponent` : the vector built from a spatial part has that
  spatial part.

## iii. Table of contents

- A. The time component
- B. The spatial part
- C. The vector with given components
- D. Derivatives of the components

## iv. References

* Wikipedia contributors, Four-vector, subsection Four-vectors in a real-valued basis (a
  four-vector has a timelike component and spacelike components).
  <https://en.wikipedia.org/wiki/Four-vector#Four-vectors_in_a_real-valued_basis>.
  [ref: wikipedia_four_vector]
* Wikipedia contributors, Four-vector, subsection Linearity (four-vectors are added, subtracted
  and multiplied by a number entrywise). <https://en.wikipedia.org/wiki/Four-vector#Linearity>.
  [ref: wikipedia_four_vector]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The time component

-/

lemma timeComponent_eq_apply_inl_zero (v : Vector d) :
    v.timeComponent = v (.inl 0) := rfl

/-- The time component of a sum of Lorentz vectors. -/
lemma timeComponent_add (v w : Vector d) :
    (v + w).timeComponent = v.timeComponent + w.timeComponent := apply_add v w _

/-- The time component of the opposite Lorentz vector is the opposite of its time component. -/
lemma timeComponent_neg (v : Vector d) :
    (-v).timeComponent = -v.timeComponent := neg_apply v _

/-- The time component of a difference of Lorentz vectors. -/
lemma timeComponent_sub (v w : Vector d) :
    (v - w).timeComponent = v.timeComponent - w.timeComponent := apply_sub v w _

/-- The time component of a rescaled Lorentz vector. -/
lemma timeComponent_smul (c : ℝ) (v : Vector d) :
    (c • v).timeComponent = c * v.timeComponent := apply_smul c v _

/-- The time component of a Lorentz vector is at most its Euclidean norm. -/
lemma timeComponent_le_norm (v : Vector d) : v.timeComponent ≤ ‖v‖ :=
  (le_abs_self _).trans (abs_component_le_norm v (Sum.inl 0))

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

/-- The squared Euclidean norm of a Lorentz vector is the square of its time component plus the
squared length of its spatial part. -/
lemma norm_sq_eq_timeComponent_sq_add_norm_spatialPart_sq (v : Vector d) :
    ‖v‖ ^ 2 = v.timeComponent ^ 2 + ‖v.spatialPart‖ ^ 2 := by
  rw [norm_eq_equivEuclid, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp [timeComponent_eq_apply_inl_zero]

/-- The spatial part of the unit vector along an axis of space is the unit vector along this
axis. -/
lemma spatialPart_basis_inr (i : Fin d) :
    (basis (Sum.inr i) : Vector d).spatialPart = EuclideanSpace.single i 1 := by
  ext j
  rw [spatialPart_basis_sum_inr]
  simp [Finsupp.single_apply, eq_comm]

/-- The direction of a nonzero spatial part of a Lorentz vector is a unit vector. -/
lemma sum_apply_inr_div_norm_spatialPart_sq (v : Vector d) (h : v.spatialPart ≠ 0) :
    ∑ i, (v (Sum.inr i) / ‖v.spatialPart‖) ^ 2 = 1 := by
  have hn : ‖v.spatialPart‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hn), EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp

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

/-- The Lorentz vector `ofTemporalComponent t` with only a time component has time component
`t`. -/
@[simp]
lemma timeComponent_ofTemporalComponent (t : ℝ) :
    (ofTemporalComponent t : Vector d).timeComponent = t := by
  simp [ofTemporalComponent]

/-- The Lorentz vector `ofTemporalComponent t` with only a time component has no spatial part. -/
@[simp]
lemma spatialPart_ofTemporalComponent (t : ℝ) :
    (ofTemporalComponent t : Vector d).spatialPart = 0 := by
  simp [ofTemporalComponent, spatialPart_smul, spatialPart_basis_inl]

/-- The Lorentz vector `ofSpatialComponent x` with only spatial components has no time
component. -/
@[simp]
lemma timeComponent_ofSpatialComponent (x : EuclideanSpace ℝ (Fin d)) :
    (ofSpatialComponent x).timeComponent = 0 := by
  simp [ofSpatialComponent, apply_sum]

/-- The Lorentz vector `ofSpatialComponent x` with only spatial components has spatial part
`x`. -/
@[simp]
lemma spatialPart_ofSpatialComponent (x : EuclideanSpace ℝ (Fin d)) :
    (ofSpatialComponent x).spatialPart = x := by
  ext i
  simp [ofSpatialComponent, apply_sum, basis_apply]

/-- The sum `ofTemporalComponent t + ofSpatialComponent x` has time component `t`. -/
lemma timeComponent_ofTemporalComponent_add_ofSpatialComponent (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ofTemporalComponent t + ofSpatialComponent x).timeComponent = t := by
  simp

/-- The sum `ofTemporalComponent t + ofSpatialComponent x` has spatial part `x`. -/
@[simp]
lemma spatialPart_ofTemporalComponent_add_ofSpatialComponent (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ofTemporalComponent t + ofSpatialComponent x).spatialPart = x := by
  simp [spatialPart_add]

/-- The components of a Lorentz vector all vanish exactly when the vector is zero. -/
lemma val_eq_zero_iff (v : Vector d) : v.val = 0 ↔ v = 0 :=
  (valLinearEquiv d).map_eq_zero_iff

/-!

## D. Derivatives of the components

-/

lemma hasDerivWithinAt_timeComponent_sub_apply_spatialPart {γ : ℝ → Vector d} {v : Vector d}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ v s t)
    (u : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :
    HasDerivWithinAt (fun r ↦ (γ r).timeComponent - u (γ r).spatialPart)
      (v.timeComponent - u v.spatialPart) s t :=
  ((temporalCLM d).hasFDerivAt.comp_hasDerivWithinAt t h).sub
    ((u.comp (spatialCLM d)).hasFDerivAt.comp_hasDerivWithinAt t h)

end Vector

end Lorentz
