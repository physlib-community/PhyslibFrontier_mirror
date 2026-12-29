/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.ExponentialMap
public import Physlib.Relativity.LorentzGroup.Rotations
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
public import PhyslibFrontier.Relativity.LorentzAlgebra.Basis
/-!

# The adjoint action of the Lorentz group on its Lie algebra

## i. Overview

A Lorentz transformation `Λ` acts on the generators of Lorentz transformations by conjugation,
`X ↦ Λ X Λ⁻¹`. This is the adjoint action. Physically it describes the same infinitesimal
transformation seen from another frame. If `X` rotates about the z axis and `Λ` is a rotation,
then `Λ X Λ⁻¹` rotates about the image under `Λ` of the z axis. In general, applying `Λ X Λ⁻¹` to
the transformed four-vector `Λ v` gives `Λ (X v)`.

Here we define the adjoint action `lorentzAlgebra.adjointAction Λ` as a map of Lie algebras from
the Lorentz algebra to itself. Conjugation keeps the Lie bracket. It is a group action: the
identity acts trivially, and acting by `Λ'` and then by `Λ` is acting by `Λ Λ'`. Conjugation
commutes with the exponential, so the finite transformation `exp(Λ X Λ⁻¹)` is `Λ exp(X) Λ⁻¹`.

For a spatial rotation `Λ` the rotation generators transform as a vector. Write
`lorentzAlgebra.rotation i` for the generator of rotations about the coordinate axis `i`. The
generator `∑ i, u i • rotation i` of rotations about the axis `u` becomes the generator of
rotations about the rotated axis. The components of the rotated axis are the spatial block of `Λ`
applied to `u`. This holds because `rotation i` acts on space as the cross product with the unit
vector along the axis `i`, and rotations commute with the cross product.

This is the action under which spin representations of the Lorentz algebra are covariant: on
spinors, a lift of `Λ` conjugates the matrix of `X` into the matrix of `Λ X Λ⁻¹`. It is also how
the components of the Pauli–Lubanski vector transform.

## ii. Key results

- `lorentzAlgebra.adjointAction` : the adjoint action `X ↦ Λ X Λ⁻¹` of a Lorentz transformation
  `Λ` on the Lorentz algebra.
- `lorentzAlgebra.adjointAction_mulVec` : `Λ X Λ⁻¹` applied to `Λ v` is `Λ (X v)`.
- `lorentzAlgebra.adjointAction_one_apply` and `lorentzAlgebra.adjointAction_mul_apply` : the
  adjoint action is a group action.
- `lorentzAlgebra.exp_adjointAction` : `exp(Λ X Λ⁻¹) = Λ exp(X) Λ⁻¹`.
- `lorentzAlgebra.adjointAction_sum_smul_rotation` : a rotation turns the generator of rotations
  about an axis into the generator of rotations about the rotated axis.
- `lorentzAlgebra.adjointAction_rotation` : under rotations the rotation generators about the
  coordinate axes transform as a vector.

## iii. Table of contents

- A. The adjoint action
- B. Action on four-vectors
- C. Group action
- D. Exponentials
- E. Rotations of the rotation generators

## iv. References

* Wikipedia contributors, Adjoint representation, section Definition (the adjoint action
  `Ad_g(X) = g X g⁻¹` of a matrix group on its Lie algebra).
  <https://en.wikipedia.org/wiki/Adjoint_representation#Definition>.
  [ref: wikipedia_adjoint_representation]
* Wikipedia contributors, 3D rotation group, section Lie algebra (the generators of rotations act
  on space as cross products, and a rotation `R` conjugates the generator about `u` into the
  generator about `R u`).
  <https://en.wikipedia.org/wiki/3D_rotation_group#Lie_algebra>.
  [ref: wikipedia_3d_rotation_group]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Lorentz algebra and its generators).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix minkowskiMatrix

namespace lorentzAlgebra

/-!

## A. The adjoint action

-/

/-- The conjugate `Λ X Λ⁻¹` of an element `X` of the Lorentz algebra by a Lorentz transformation
`Λ` lies again in the Lorentz algebra. -/
lemma mul_mul_inv_mem (Λ : LorentzGroup 3) (X : lorentzAlgebra) :
    Λ.1 * X.1 * (Λ⁻¹).1 ∈ lorentzAlgebra := by
  have h1 : Λ.1ᵀ * η = η * (Λ⁻¹).1 := by
    simp only [LorentzGroup.inv_eq_dual, dual, ← mul_assoc, minkowskiMatrix.sq, one_mul]
  have h2 : (Λ⁻¹).1ᵀ = η * Λ.1 * η := by
    simp only [LorentzGroup.inv_eq_dual, dual, transpose_mul, transpose_transpose,
      minkowskiMatrix.eq_transpose, mul_assoc]
  rw [mem_iff]
  calc (Λ.1 * X.1 * (Λ⁻¹).1)ᵀ * η = η * Λ.1 * η * (X.1ᵀ * η) * (Λ⁻¹).1 := by
        rw [transpose_mul, transpose_mul, h2]
        simp only [mul_assoc, h1]
    _ = -η * (Λ.1 * X.1 * (Λ⁻¹).1) := by
        rw [transpose_eta]
        simp only [neg_mul, mul_neg, ← mul_assoc, mul_assoc _ η η, minkowskiMatrix.sq, mul_one]

/-- The adjoint action of a Lorentz transformation `Λ` on the Lorentz algebra, `X ↦ Λ X Λ⁻¹`. It
is the generator `X` seen from the frame obtained by applying `Λ`. Conjugation keeps the Lie
bracket, so it is a map of Lie algebras. -/
noncomputable def adjointAction (Λ : LorentzGroup 3) : lorentzAlgebra →ₗ⁅ℝ⁆ lorentzAlgebra where
  toFun X := ⟨Λ.1 * X.1 * (Λ⁻¹).1, mul_mul_inv_mem Λ X⟩
  map_add' X Y := Subtype.ext <| by
    simp only [AddMemClass.coe_add, mul_add, add_mul]
  map_smul' r X := Subtype.ext <| by
    simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  map_lie' {X Y} := Subtype.ext <| by
    have h : (Λ⁻¹).1 * Λ.1 = 1 := by
      rw [LorentzGroup.coe_inv, LorentzGroup.subtype_inv_mul]
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, mul_sub, sub_mul]
    simp only [mul_assoc, ← mul_assoc (Λ⁻¹).1 Λ.1, h, one_mul]

/-- The matrix of `Λ X Λ⁻¹`, the adjoint action of a Lorentz transformation `Λ` on an element `X`
of the Lorentz algebra. -/
lemma coe_adjointAction_apply (Λ : LorentzGroup 3) (X : lorentzAlgebra) :
    (adjointAction Λ X).1 = Λ.1 * X.1 * (Λ⁻¹).1 := rfl

/-!

## B. Action on four-vectors

-/

/-- The conjugated generator acts on transformed four-vectors as the original generator acts on
the original ones. Let `Λ` be a Lorentz transformation, `X` an element of the Lorentz algebra and
`v` a four-vector. Then `Λ X Λ⁻¹` applied to `Λ • v` is `Λ` applied to `X v`. -/
lemma adjointAction_mulVec (Λ : LorentzGroup 3) (X : lorentzAlgebra) (v : Lorentz.Vector 3) :
    (⟨(adjointAction Λ X).1 *ᵥ (Λ • v).val⟩ : Lorentz.Vector 3) =
      Λ • (⟨X.1 *ᵥ v.val⟩ : Lorentz.Vector 3) := by
  have h : (Λ⁻¹).1 * Λ.1 = 1 := by
    rw [LorentzGroup.coe_inv, LorentzGroup.subtype_inv_mul]
  rw [Lorentz.Vector.smul_eq_mulVec, Lorentz.Vector.smul_eq_mulVec, coe_adjointAction_apply,
    mulVec_mulVec, mul_assoc, mul_assoc, h, mul_one, ← mulVec_mulVec]

/-!

## C. Group action

-/

/-- The identity Lorentz transformation leaves every generator unchanged. -/
@[simp]
lemma adjointAction_one_apply (X : lorentzAlgebra) : adjointAction 1 X = X := by
  refine Subtype.ext ?_
  rw [coe_adjointAction_apply, inv_one, lorentzGroupIsGroup_one_coe, one_mul,
    mul_one]

/-- Conjugating first by `Λ'` and then by `Λ` is conjugating by the product `Λ Λ'`. So the
adjoint action is an action of the Lorentz group. -/
lemma adjointAction_mul_apply (Λ Λ' : LorentzGroup 3) (X : lorentzAlgebra) :
    adjointAction (Λ * Λ') X = adjointAction Λ (adjointAction Λ' X) := by
  refine Subtype.ext ?_
  simp only [coe_adjointAction_apply, _root_.mul_inv_rev, lorentzGroupIsGroup_mul_coe,
    mul_assoc]

/-!

## D. Exponentials

-/

/-- The finite transformation generated by the conjugated generator is the conjugated finite
transformation. Let `Λ` be a Lorentz transformation and `X` an element of the Lorentz algebra.
Then `exp(Λ X Λ⁻¹) = Λ exp(X) Λ⁻¹`. -/
lemma exp_adjointAction (Λ : LorentzGroup 3) (X : lorentzAlgebra) :
    NormedSpace.exp (adjointAction Λ X).1 = Λ.1 * NormedSpace.exp X.1 * (Λ⁻¹).1 := by
  rw [coe_adjointAction_apply, LorentzGroup.coe_inv,
    Matrix.exp_conj _ _ (isUnit_of_invertible _)]

/-!

## E. Rotations of the rotation generators

-/

/-- A spatial rotation `Λ` turns the generator of rotations about an axis `u` into the generator
of rotations about the rotated axis, whose components are the spatial block of `Λ` applied to
`u`. -/
lemma adjointAction_sum_smul_rotation {Λ : LorentzGroup 3} (hΛ : Λ ∈ LorentzGroup.Rotations 3)
    (u : Fin 3 → ℝ) :
    adjointAction Λ (∑ i, u i • rotation i) =
      ∑ i, (∑ j, Λ.1 (Sum.inr i) (Sum.inr j) * u j) • rotation i := by
  set R := LorentzGroup.ofSpecialOrthogonal.symm ⟨Λ, hΛ⟩
  have h1 : Λ.1 = fromBlocks 1 0 0 R.1 :=
    (congrArg (fun x : LorentzGroup.Rotations 3 => x.1.1)
      (LorentzGroup.ofSpecialOrthogonal.apply_symm_apply ⟨Λ, hΛ⟩)).symm
  have h2 : (Λ⁻¹).1 = fromBlocks 1 0 0 R.1ᵀ := by
    have h := congrArg (fun x : LorentzGroup.Rotations 3 => x.1.1)
      (map_inv LorentzGroup.ofSpecialOrthogonal R)
    simp only [R, MulEquiv.apply_symm_apply] at h
    exact h.symm
  have h3 : (fun i => ∑ j, Λ.1 (Sum.inr i) (Sum.inr j) * u j) = R.1 *ᵥ u := rfl
  refine Subtype.ext ?_
  rw [coe_adjointAction_apply, sum_smul_rotation_val, sum_smul_rotation_val, h3, h1, h2,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc, ← Matrix.mul_crossProductMatrix_mul_transpose R.2]

/-- Under a spatial rotation `Λ` the rotation generators transform as a vector. The rotation
generator about the coordinate axis `i` becomes the sum over the axes `j` of the entry of `Λ` in
row `j` and column `i` times the rotation generator about the axis `j`. -/
lemma adjointAction_rotation {Λ : LorentzGroup 3} (hΛ : Λ ∈ LorentzGroup.Rotations 3)
    (i : Fin 3) :
    adjointAction Λ (rotation i) = ∑ j, Λ.1 (Sum.inr j) (Sum.inr i) • rotation j := by
  simpa [Pi.single_apply] using adjointAction_sum_smul_rotation hΛ (Pi.single i 1)

end lorentzAlgebra
