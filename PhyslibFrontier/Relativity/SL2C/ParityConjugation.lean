/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.MomentumReversal
public import PhyslibFrontier.Relativity.SL2C.CayleyKlein
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# Parity conjugation in `SL(2, ℂ)`

## i. Overview

Parity reflects space through the origin. It is a Lorentz transformation, but not a restricted
one, so it has no lift to `SL(2, ℂ)`. Still, conjugating a restricted Lorentz transformation by
parity gives again a restricted Lorentz transformation. A boost with velocity `v⃗` becomes the
boost with velocity `-v⃗`, and a rotation is unchanged. This conjugation lifts to `SL(2, ℂ)`. It
sends a matrix `A` to `(A⁻¹)ᴴ`, the inverse of its conjugate transpose. This is the matrix by which
`A` acts on Physlib's dual right-handed Weyl spinors, `DualRightHandedWeyl`, while it acts on
left-handed ones by `A` itself. So parity exchanges the two chiralities.

In this module the lift is `Lorentz.SL2C.parityConjugation`, an automorphism of `SL(2, ℂ)`. Its
Lorentz transformation is parity times the Lorentz transformation of `A` times parity. It is its
own inverse. It fixes every element of `SU(2)`, the lifts of rotations. It sends every Hermitian
element, the lift of a pure boost, to its inverse.

Parity conjugation is used to describe how parity and time reversal act on boosts in the
one-particle spaces.

## ii. Key results

- `Lorentz.SL2C.parityConjugation` : the automorphism `A ↦ (A⁻¹)ᴴ` of `SL(2, ℂ)`.
- `Lorentz.SL2C.toLorentzGroup_parityConjugation` : its Lorentz transformation is the Lorentz
  transformation of `A` conjugated by parity.
- `Lorentz.SL2C.parityConjugation_parityConjugation` : it is its own inverse.
- `Lorentz.SL2C.parityConjugation_of_mem_specialUnitaryGroup` : it fixes the lifts of rotations.
- `Lorentz.SL2C.parityConjugation_of_isHermitian` : it inverts the lifts of pure boosts.
- `Lorentz.SL2C.continuous_parityConjugation` : it is continuous.
- `Lorentz.SL2C.parityConjugation_mem_comap_stabilizer` : it sends the lifted little group of a
  four-momentum to that of its parity transform.
- `Lorentz.SL2C.parityConjugation_mul_mem_comap_stabilizer` : for an `SL(2, ℂ)` matrix `J` taking a
  four-momentum to its parity transform, the product of `J` with its parity conjugate leaves the
  four-momentum unchanged.
- `Lorentz.SL2C.momentumReversal_toRestrictedLorentzGroup_parityConjugation_smul` : momentum
  reversal turns the Lorentz transformation of `A` into that of its parity conjugate.

## iii. Table of contents

- A. Parity conjugation
- B. Lorentz transformations

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, where the parity transformation
  `P` conjugates a Lorentz transformation `Λ` into `P Λ P⁻¹`. [ref: weinberg1995_qft1]
* Wikipedia, Bispinor, section Choosing Dirac matrices, where a left-handed spinor transforms by
  `A` and a right-handed one by `(A⁻¹)ᴴ`.
  <https://en.wikipedia.org/wiki/Bispinor#Choosing_Dirac_matrices>. [ref: wikipedia_bispinor]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace SL2C

open MatrixGroups Matrix

/-!

## A. Parity conjugation

-/

/-- Parity conjugation in `SL(2, ℂ)`, the automorphism sending a matrix `A` to `(A⁻¹)ᴴ`, the
inverse of its conjugate transpose. It lifts the conjugation of restricted Lorentz transformations
by parity. -/
def parityConjugation : SL(2, ℂ) ≃* SL(2, ℂ) where
  toFun A := Matrix.SpecialLinearGroup.mk ((A⁻¹ : SL(2, ℂ)).1ᴴ)
    (by rw [det_conjTranspose, (A⁻¹).2, star_one])
  invFun A := Matrix.SpecialLinearGroup.mk ((A⁻¹ : SL(2, ℂ)).1ᴴ)
    (by rw [det_conjTranspose, (A⁻¹).2, star_one])
  left_inv A := by
    refine Subtype.ext ?_
    simp only [SpecialLinearGroup.coe_mk, SpecialLinearGroup.coe_inv, adjugate_conjTranspose,
      conjTranspose_conjTranspose]
    rw [← SpecialLinearGroup.coe_inv, ← SpecialLinearGroup.coe_inv, inv_inv]
  right_inv A := by
    refine Subtype.ext ?_
    simp only [SpecialLinearGroup.coe_mk, SpecialLinearGroup.coe_inv, adjugate_conjTranspose,
      conjTranspose_conjTranspose]
    rw [← SpecialLinearGroup.coe_inv, ← SpecialLinearGroup.coe_inv, inv_inv]
  map_mul' A B := by
    refine Subtype.ext ?_
    simp only [SpecialLinearGroup.coe_mk, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul,
      conjTranspose_mul]

lemma coe_parityConjugation (A : SL(2, ℂ)) :
    (parityConjugation A).1 = (A⁻¹ : SL(2, ℂ)).1ᴴ := rfl

/-- Parity conjugation in `SL(2, ℂ)` is its own inverse, as conjugation by parity is. -/
lemma parityConjugation_parityConjugation (A : SL(2, ℂ)) :
    parityConjugation (parityConjugation A) = A :=
  parityConjugation.symm_apply_apply A

/-- The inverse of parity conjugation in `SL(2, ℂ)` is parity conjugation itself. -/
lemma parityConjugation_symm : parityConjugation.symm = parityConjugation := rfl

/-- Parity conjugation fixes every element of `SU(2)`, the lift of a rotation. -/
lemma parityConjugation_of_mem_specialUnitaryGroup {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : parityConjugation A = A := by
  refine Subtype.ext ?_
  rw [coe_parityConjugation, coe_inv_of_mem_specialUnitaryGroup hA, conjTranspose_conjTranspose]

/-- Parity conjugation sends every Hermitian element of `SL(2, ℂ)`, the lift of a pure boost, to
its inverse. -/
lemma parityConjugation_of_isHermitian {A : SL(2, ℂ)} (hA : A.1.IsHermitian) :
    parityConjugation A = A⁻¹ := by
  refine Subtype.ext ?_
  rw [coe_parityConjugation, SpecialLinearGroup.coe_inv, adjugate_conjTranspose, hA.eq]

/-- The parity conjugate of an `SL(2, ℂ)` matrix depends continuously on the matrix. -/
lemma continuous_parityConjugation : Continuous (parityConjugation : SL(2, ℂ) → SL(2, ℂ)) := by
  have h : Continuous fun A : SL(2, ℂ) => A⁻¹ := continuous_inv
  exact h.subtypeVal.matrix_conjTranspose.subtype_mk _

/-!

## B. Lorentz transformations

-/

/-- The Lorentz transformation of the parity conjugate of an `SL(2, ℂ)` matrix `A` is the Lorentz
transformation of `A` conjugated by parity. -/
lemma toLorentzGroup_parityConjugation (A : SL(2, ℂ)) :
    toLorentzGroup (parityConjugation A) =
      LorentzGroup.parity * toLorentzGroup A * LorentzGroup.parity := by
  have h (v : Lorentz.Vector 3) : toLorentzGroup (parityConjugation A) • v =
      (LorentzGroup.parity * toLorentzGroup A * LorentzGroup.parity : LorentzGroup 3) • v := by
    refine Vector.toHermitianMatrix_injective ?_
    rw [mul_smul, mul_smul, ← mul_toHermitianMatrix_mul_conjTranspose]
    have hP (w : Lorentz.Vector 3) : Vector.toHermitianMatrix
        ((LorentzGroup.parity : LorentzGroup 3) • w) = (Vector.toHermitianMatrix w).adjugate := by
      rw [Vector.toHermitianMatrix_parity_smul, Vector.adjugate_toHermitianMatrix]
    rw [hP, ← mul_toHermitianMatrix_mul_conjTranspose, hP, adjugate_mul_distrib,
      adjugate_mul_distrib, adjugate_adjugate' _, coe_parityConjugation,
      SpecialLinearGroup.coe_inv, conjTranspose_conjTranspose, adjugate_conjTranspose, mul_assoc,
      Fintype.card_fin, Nat.sub_self, pow_zero, one_smul]
  exact Subtype.ext (Matrix.ext fun μ ν => by
    rw [← Vector.lorentzGroup_smul_basis_apply, ← Vector.lorentzGroup_smul_basis_apply, h])

/-- The parity conjugate of an `SL(2, ℂ)` matrix `A` moves the parity transform of a four-vector
`v` to the parity transform of the four-vector to which `A` moves `v`. -/
lemma toLorentzGroup_parityConjugation_smul_parity_smul (A : SL(2, ℂ)) (v : Lorentz.Vector 3) :
    toLorentzGroup (parityConjugation A) • (LorentzGroup.parity : LorentzGroup 3) • v =
      (LorentzGroup.parity : LorentzGroup 3) • toLorentzGroup A • v := by
  rw [toLorentzGroup_parityConjugation, mul_smul, mul_smul, LorentzGroup.parity_smul_parity_smul]

/-- Parity conjugation sends the lifted little group of a four-momentum `p` to the lifted little
group of its parity transform. -/
lemma parityConjugation_mem_comap_stabilizer {A : SL(2, ℂ)} {p : Lorentz.Vector 3}
    (hA : A ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      toRestrictedLorentzGroup) :
    parityConjugation A ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      ((LorentzGroup.parity : LorentzGroup 3) • p)).comap toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup] at hA ⊢
  rw [toLorentzGroup_parityConjugation_smul_parity_smul, hA]

/-- For an `SL(2, ℂ)` matrix `J` taking the four-momentum `q` to its parity transform, the product
of `J` with its parity conjugate leaves `q` unchanged. -/
lemma parityConjugation_mul_mem_comap_stabilizer {J : SL(2, ℂ)} {q : Lorentz.Vector 3}
    (hJ : toLorentzGroup J • q = (LorentzGroup.parity : LorentzGroup 3) • q) :
    parityConjugation J * J ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap
      toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup, map_mul, mul_smul, hJ,
    toLorentzGroup_parityConjugation_smul_parity_smul, hJ, LorentzGroup.parity_smul_parity_smul]

/-- On an orbit of four-momenta, reversing the momentum after the Lorentz transformation of the
parity conjugate of an `SL(2, ℂ)` matrix `A` is the same as reversing the momentum before the
Lorentz transformation of `A`. -/
lemma momentumReversal_toRestrictedLorentzGroup_parityConjugation_smul (A : SL(2, ℂ))
    {q : Lorentz.Vector 3} (k : MulAction.orbit (LorentzGroup.restricted 3) q) :
    Vector.momentumReversal q (toRestrictedLorentzGroup (parityConjugation A) • k) =
      toRestrictedLorentzGroup A • Vector.momentumReversal q k := by
  refine Subtype.ext ?_
  simp only [Vector.coe_momentumReversal_apply, MulAction.orbit.coe_smul, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup]
  rw [← toLorentzGroup_parityConjugation_smul_parity_smul, parityConjugation_parityConjugation]

end SL2C

end Lorentz
