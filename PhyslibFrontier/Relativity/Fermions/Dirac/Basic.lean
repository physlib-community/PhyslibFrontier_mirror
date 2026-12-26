/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Dirac.Basic
/-!

# Dirac fermions in the chiral basis

## i. Overview

Physlib's Dirac fermion `Fermion.Dirac` is a pair of a left-handed Weyl spinor and a dual
right-handed Weyl spinor. Its chiral basis `Fermion.Dirac.chiralBasis` lists the two components of
the left-handed spinor, then the two of the dual right-handed one. In this module we write the
coordinates of a Dirac fermion in this basis, and the matrix of the action of `SL(2, ℂ)`. The
left-handed spinor transforms with the matrix `A` itself, and the dual right-handed one with
`(A⁻¹)ᴴ`. These two formulas turn statements about Dirac fermions into statements about `4 × 4`
matrices, as Physlib already does for the gamma matrices. The matrix `-1` of `SL(2, ℂ)`, the lift
of the rotation by `2 π`, acts as minus the identity. Physlib's Dirac fermions carry no topology,
so derivatives and integrals of spinor fields are taken in the chiral coordinates. The action of
`SL(2, ℂ)` on these coordinates is the continuous linear equivalence
`Fermion.Dirac.repCoordCLE A`. We also note that a Dirac fermion is
zero exactly when both of its Weyl components are. The negative of a Dirac fermion negates both
of its Weyl components, and a complex multiple of a Dirac fermion multiplies each component.

## ii. Key results

- `Fermion.Dirac.chiralBasis_repr_mk` : the chiral coordinates of a Dirac fermion.
- `Fermion.Dirac.rep_toMatrix` : the action of `SL(2, ℂ)` is block diagonal in the chiral basis.
- `Fermion.Dirac.rep_neg_one` : the matrix `-1` acts as minus the identity.
- `Fermion.Dirac.repCoordCLE` : the action of `SL(2, ℂ)` on the chiral coordinates.
- `Fermion.Dirac.mk_eq_zero_iff` : a Dirac fermion is zero exactly when both Weyl components are.

## iii. Table of contents

- A. Chiral coordinates
- B. The matrix of the Lorentz action
- C. Zero, negatives and multiples in Weyl components

## iv. References

* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  sections 2–3, eq. (9), p. 615, four-component relativistic electron wave function and its
  Lorentz transformation.
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6>. [ref: dirac_1928]
* Wikipedia, Bispinor, section Choosing Dirac matrices, for the block-diagonal Lorentz action on
  Dirac spinors in the chiral basis.
  <https://en.wikipedia.org/wiki/Bispinor#Choosing_Dirac_matrices>. [ref: wikipedia_bispinor]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open Matrix MatrixGroups

/-!

## A. Chiral coordinates

-/

/-- The chiral coordinates of a Dirac fermion are the two components of its left-handed spinor,
followed by the two components of its dual right-handed spinor. -/
lemma chiralBasis_repr_mk (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    ⇑(chiralBasis.repr ⟨ψ, χ⟩) = ![ψ.val 0, ψ.val 1, χ.val 0, χ.val 1] := by
  have eta : ∀ d : Dirac, (⟨d.left, d.dualRight⟩ : Dirac) = d := fun _ => rfl
  have h : (⟨ψ, χ⟩ : Dirac) =
      ∑ i, ![ψ.val 0, ψ.val 1, χ.val 0, χ.val 1] i • chiralBasis i := by
    rw [Fin.sum_univ_four, show (0 : Fin 4) = Fin.castAdd 2 (0 : Fin 2) from rfl,
      show (1 : Fin 4) = Fin.castAdd 2 (1 : Fin 2) from rfl,
      show (2 : Fin 4) = Fin.natAdd 2 (0 : Fin 2) from rfl,
      show (3 : Fin 4) = Fin.natAdd 2 (1 : Fin 2) from rfl, chiralBasis_cast_add,
      chiralBasis_cast_add, chiralBasis_nat_add, chiralBasis_nat_add]
    refine Eq.trans ?_ (eta _)
    conv_lhs => rw [LeftHandedWeyl.eq_sum_basis ψ, DualRightHandedWeyl.eq_sum_basis χ]
    simp [Fin.sum_univ_two]
  rw [h, chiralBasis.repr_sum_self]

/-!

## B. The matrix of the Lorentz action

-/

/-- In the chiral basis, an `SL(2, ℂ)` matrix `A` acts on Dirac fermions by the block diagonal
matrix with blocks `A` and `(A⁻¹)ᴴ`. The left-handed spinor transforms with `A` and the dual
right-handed spinor with `(A⁻¹)ᴴ`. -/
lemma rep_toMatrix (A : SL(2, ℂ)) :
    LinearMap.toMatrix chiralBasis chiralBasis (rep A) =
      (fromBlocks A.1 0 0 (A.1⁻¹)ᴴ).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm := by
  have hL : (0 : LeftHandedWeyl).val = 0 := LeftHandedWeyl.toFin2ℂEquiv.map_zero
  have hR : (0 : DualRightHandedWeyl).val = 0 := DualRightHandedWeyl.toFin2ℂEquiv.map_zero
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  rw [LinearMap.toMatrix_apply]
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases j with j | j
  · rw [finSumFinEquiv_apply_left, chiralBasis_cast_add, rep_apply_mk, chiralBasis_repr_mk,
      LeftHandedWeyl.rep_apply, LeftHandedWeyl.basis_val, map_zero, hR]
    rcases i with i | i <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;>
      fin_cases i <;> fin_cases j <;> simp
  · rw [finSumFinEquiv_apply_right, chiralBasis_nat_add, rep_apply_mk, chiralBasis_repr_mk,
      DualRightHandedWeyl.rep_apply, DualRightHandedWeyl.basis_val, map_zero, hL]
    rcases i with i | i <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;>
      fin_cases i <;> fin_cases j <;> simp

/-- The `SL(2, ℂ)` matrix `-1` acts on Dirac fermions as minus the identity. It is a lift of the
identity Lorentz transformation, and it is the lift of the rotation by `2 π`. So a Dirac fermion
changes sign under a full turn. -/
lemma rep_neg_one : rep (-1 : SL(2, ℂ)) = -1 := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = -1 := inv_eq_left_inv (by simp)
  rw [rep_toMatrix, map_neg, LinearMap.toMatrix_one, SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_one, h]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;> simp [Matrix.one_apply, eq_comm]

/-- The action of the `SL(2, ℂ)` matrix `A` on the chiral coordinates of Dirac fermions, as a
continuous linear equivalence of `Fin 4 → ℂ`. Physlib's Dirac fermions carry no topology. So
derivatives and integrals of spinor fields are taken in the chiral coordinates, and the Lorentz
action is moved through them in this form. -/
noncomputable def repCoordCLE (A : SL(2, ℂ)) : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) :=
  (chiralBasis.equivFun.symm ≪≫ₗ LinearEquiv.ofBijective (rep A) (rep.apply_bijective A) ≪≫ₗ
    chiralBasis.equivFun).toContinuousLinearEquiv

/-- The action of the `SL(2, ℂ)` matrix `A` on the chiral coordinates `v` is given by turning
them into a Dirac fermion, applying `rep A`, and taking the chiral coordinates again. -/
lemma repCoordCLE_apply (A : SL(2, ℂ)) (v : Fin 4 → ℂ) :
    repCoordCLE A v = chiralBasis.equivFun (rep A (chiralBasis.equivFun.symm v)) := rfl

/-- Applying `rep A` to the Dirac fermion with chiral coordinates `v` gives the Dirac fermion with
chiral coordinates `repCoordCLE A v`. Here `A` is an `SL(2, ℂ)` matrix. -/
lemma rep_chiralBasis_equivFun_symm (A : SL(2, ℂ)) (v : Fin 4 → ℂ) :
    rep A (chiralBasis.equivFun.symm v) = chiralBasis.equivFun.symm (repCoordCLE A v) := by
  rw [repCoordCLE_apply, LinearEquiv.symm_apply_apply]

/-!

## C. Zero, negatives and multiples in Weyl components

-/

/-- A Dirac fermion is zero exactly when both its left-handed and its dual right-handed spinor
are zero. -/
@[simp]
lemma mk_eq_zero_iff (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    (⟨ψ, χ⟩ : Dirac) = 0 ↔ ψ = 0 ∧ χ = 0 := by
  rw [← decomposeLinEquiv.map_eq_zero_iff]
  exact Prod.mk_eq_zero

/-- A complex multiple of a Dirac fermion multiplies both of its Weyl components. -/
@[simp]
lemma smul_mk (a : ℂ) (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    a • (⟨ψ, χ⟩ : Dirac) = ⟨a • ψ, a • χ⟩ := rfl

/-- The negative of a Dirac fermion negates both of its Weyl components. -/
@[simp]
lemma neg_mk (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    -(⟨ψ, χ⟩ : Dirac) = ⟨-ψ, -χ⟩ := rfl

end Dirac

end Fermion
