/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# Computing with the Minkowski product

## i. Overview

The vector between two events is a difference of Lorentz vectors. In this module we expand the
Minkowski product of such a difference with itself. We also compute the Minkowski product with the
unit vector in the time direction, and with a vector in the plane of the time direction and an axis
of space. Rescaling by a positive factor gives a timelike vector the Minkowski square of any other
timelike vector, and likewise for spacelike vectors. A vector that is not spacelike and has zero
time component is zero.

The Minkowski product is linear in each of its two vectors. For the second vector this is `map_add`,
`map_sub` and `map_smul`. For the first it is Mathlib's `ContinuousLinearMap.map_add₂`,
`ContinuousLinearMap.map_sub₂` and `ContinuousLinearMap.map_smul₂`.

We then look at linear maps which change all Minkowski products by the same positive factor. A
Lorentz transformation preserves the Minkowski product of any two vectors. A dilation changes the
units of length and time, so it multiplies all Minkowski products by the same positive constant. We
show that every linear map of this kind is a Lorentz transformation combined with a dilation.

## ii. Key results

- `Lorentz.Vector.minkowskiProduct_basis_inl_self` : the unit vector in the time direction has
  Minkowski square one.
- `Lorentz.Vector.minkowskiProduct_sub_sub_self` : the Minkowski product of a difference with
  itself.
- `Lorentz.Vector.minkowskiProduct_basis_add_smul_basis` : the Minkowski product with a vector
  in the plane of the time direction and an axis of space.
- `Lorentz.Vector.exists_pos_minkowskiProduct_smul_self_eq` : if two vectors are both timelike or
  both spacelike, then rescaling the first by a positive factor gives it the Minkowski square of the
  second.
- `Lorentz.Vector.exists_forall_eq_smul_of_minkowskiProduct_eq_mul` : a linear map which multiplies
  all Minkowski products by the same positive constant is a Lorentz transformation combined with a
  dilation.

## iii. Table of contents

- A. Products with the unit vectors
- B. Products of a vector with itself
- C. Linear maps which rescale the Minkowski product

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.1, for the Minkowski
  product and for timelike, lightlike and spacelike vectors.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS1>. [ref: giulini2006_special_relativity]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman. Its conclusion is a Lorentz transformation combined with
  a dilation, as in section C of this module.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. Products with the unit vectors

-/

/-- The Minkowski product of the unit vector in the time direction with a vector is the time
component of the vector. -/
lemma minkowskiProduct_basis_inl_left (w : Vector d) :
    ⟪basis (Sum.inl 0), w⟫ₘ = w.timeComponent := by
  rw [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul]

/-- The unit vector in the time direction has Minkowski square one. -/
lemma minkowskiProduct_basis_inl_self :
    ⟪(basis (Sum.inl 0) : Vector d), basis (Sum.inl 0)⟫ₘ = 1 := by
  rw [minkowskiProduct_basis_inl_left, timeComponent_basis_sum_inl]

/-- The Minkowski product of a vector with the sum of the unit vector in the time direction and a
multiple of the unit vector along an axis of space. -/
lemma minkowskiProduct_basis_add_smul_basis (u : Vector d) (i : Fin d) (s : ℝ) :
    ⟪u, basis (Sum.inl 0) + s • basis (Sum.inr i)⟫ₘ = u.timeComponent - s * u.spatialPart i := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_add, timeComponent_smul,
    timeComponent_basis_sum_inl, timeComponent_basis_sum_inr, spatialPart_add, spatialPart_smul,
    spatialPart_basis_inl, spatialPart_basis_inr, zero_add, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp

/-!

## B. Products of a vector with itself

-/

/-- The Minkowski product of a vector with itself does not change when the vector is reversed. -/
lemma minkowskiProduct_neg_neg (u : Vector d) : ⟪-u, -u⟫ₘ = ⟪u, u⟫ₘ := by
  rw [minkowskiProduct.map_neg₂, map_neg, neg_neg]

/-- The Minkowski product of the vector between two events with itself does not depend on the order
of the events. -/
lemma minkowskiProduct_sub_sub_self_comm (p q : Vector d) :
    ⟪p - q, p - q⟫ₘ = ⟪q - p, q - p⟫ₘ := by
  rw [← neg_sub q p, minkowskiProduct_neg_neg]

/-- The Minkowski product of a difference of vectors with itself. -/
lemma minkowskiProduct_sub_sub_self (u v : Vector d) :
    ⟪u - v, u - v⟫ₘ = ⟪u, u⟫ₘ - 2 * ⟪u, v⟫ₘ + ⟪v, v⟫ₘ := by
  rw [ContinuousLinearMap.map_sub₂, map_sub, map_sub, minkowskiProduct_symm v u]
  ring

/-- If two vectors are both timelike or both spacelike, then rescaling the first by a positive
factor gives it the Minkowski square of the second. -/
lemma exists_pos_minkowskiProduct_smul_self_eq {u v : Vector d} (h : 0 < ⟪v, v⟫ₘ / ⟪u, u⟫ₘ) :
    ∃ c : ℝ, 0 < c ∧ ⟪c • u, c • u⟫ₘ = ⟪v, v⟫ₘ :=
  ⟨√(⟪v, v⟫ₘ / ⟪u, u⟫ₘ), Real.sqrt_pos.mpr h, by
    rw [minkowskiProduct_smul_self, Real.sq_sqrt h.le,
      div_mul_cancel₀ _ fun h0 => h.ne' (by rw [h0, div_zero])]⟩

/-- A Lorentz vector that is not spacelike and has zero time component is zero. For example, a
four-momentum that is not spacelike and has no energy has no momentum either. -/
lemma eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero {u : Vector d}
    (hu : 0 ≤ ⟪u, u⟫ₘ) (h0 : u.timeComponent = 0) : u = 0 := by
  rw [minkowskiProduct_self_eq_sq_sub, h0] at hu
  exact eq_zero_of_timeComponent_of_spatialPart h0
    (norm_eq_zero.mp (by nlinarith [norm_nonneg u.spatialPart]))

/-!

## C. Linear maps which rescale the Minkowski product

-/

/-- A linear map which multiplies all Minkowski products by the same positive constant is a Lorentz
transformation combined with a dilation. -/
lemma exists_forall_eq_smul_of_minkowskiProduct_eq_mul {f : Vector d →ₗ[ℝ] Vector d} {k : ℝ}
    (hk : 0 < k) (hf : ∀ p q, ⟪f p, f q⟫ₘ = k * ⟪p, q⟫ₘ) :
    ∃ Λ : LorentzGroup d, ∀ p, f p = √k • Λ • p := by
  have hlorentz : IsLorentz ((√k)⁻¹ • f) := (isLorentz_iff _).mpr fun p q => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.map_smul₂, map_smul, hf,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hk.le,
      inv_mul_cancel₀ hk.ne', one_mul]
  refine ⟨⟨_, (isLorentz_iff_toMatrix_mem_lorentzGroup _).mp hlorentz⟩, fun p => ?_⟩
  rw [smul_eq_mulVec, ← map_apply_eq_basis_mulVec, LinearMap.smul_apply,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hk).ne']

end Vector

end Lorentz
