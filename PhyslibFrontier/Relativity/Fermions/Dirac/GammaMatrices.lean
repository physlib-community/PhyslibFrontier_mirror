/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Dirac.GammaMatrices
public import PhyslibFrontier.Relativity.Fermions.Dirac.Basic
public import PhyslibFrontier.Relativity.SL2C.Basic
/-!

# Lorentz covariance of the gamma matrices

## i. Overview

Physlib's Clifford multiplication `Fermion.Dirac.gammaMatrix v` is the Dirac slash `v̸` of a
four-vector `v`, acting on Dirac fermions. Take a matrix `A` in `SL(2, ℂ)`. Four-vectors
transform with the Lorentz transformation `Λ`, which is `Lorentz.SL2C.toLorentzGroup A`. Dirac
fermions transform with `S(Λ)`, which is `Fermion.Dirac.rep A`. Its inverse `S(Λ)⁻¹` is
`rep A⁻¹`. The gamma matrices are Lorentz covariant: the transformed slash of a vector is the
slash of the transformed vector. This is the identity `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸` of the textbooks.
It is the reason the Dirac equation takes the same form in every inertial frame. For the
upper-index gamma matrices `γ^ν`, which are `Fermion.Dirac.gamma ν`, it reads
`S(Λ) γ^ν S(Λ)⁻¹ = (Λ⁻¹)^ν_μ γ^μ`.

We prove it in the chiral basis. There, `rep A` has the blocks `A` and `(A⁻¹)ᴴ`, and
`gammaMatrix v` has the off-diagonal blocks `v⁰ - v⃗·σ⃗` and `v⁰ + v⃗·σ⃗`. The first block
transforms as `M ↦ A M Aᴴ`, by the definition of `toLorentzGroup`. The second is its adjugate, so
it transforms as `M ↦ (A⁻¹)ᴴ M A⁻¹`.

We also give the action of `gamma (Sum.inl 0)`, the time gamma matrix. It exchanges the
left-handed and dual right-handed components. For a fermion at rest, the Dirac equation therefore
relates its left-handed and dual right-handed components.

## ii. Key results

- `Fermion.Dirac.gamma_inl_zero_apply` : the time gamma matrix exchanges the two Weyl components.
- `Fermion.Dirac.rep_mul_gammaMatrix` : the Lorentz covariance of the gamma matrices.
- `Fermion.Dirac.rep_mul_gammaMatrix_mul_rep_inv` : the textbook form of the covariance,
  `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸`.
- `Fermion.Dirac.gammaMatrix_rep_apply` : the slash of the transformed vector, applied to the
  transformed spinor, is the transform of the original slash applied to the original spinor.
- `Fermion.Dirac.rep_mul_gamma` : the Lorentz covariance of the upper-index gamma matrices.

## iii. Table of contents

- A. The time gamma matrix
- B. Lorentz covariance

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for the action of `SL(2, ℂ)` on four-vectors written as Hermitian
  matrices.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]
* Wikipedia, Gamma matrices, section Physical structure, for the Lorentz covariance of the gamma
  matrices. <https://en.wikipedia.org/wiki/Gamma_matrices#Physical_structure>.
  [ref: wikipedia_gamma_matrices]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.2, for the Lorentz
  covariance of the gamma matrices. [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open Matrix MatrixGroups PauliMatrix

/-!

## A. The time gamma matrix

-/

/-- The time gamma matrix `gamma (Sum.inl 0)` exchanges the components of the left-handed and the
dual right-handed spinor of a Dirac fermion. -/
lemma gamma_inl_zero_apply (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    gamma (Sum.inl 0) ⟨ψ, χ⟩ = ⟨⟨χ.val⟩, ⟨ψ.val⟩⟩ := by
  apply chiralBasis.repr.injective
  ext i
  rw [← LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis, gamma_toMatrix,
    chiralBasis_repr_mk, chiralBasis_repr_mk]
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-!

## B. Lorentz covariance

-/

/-- The Lorentz covariance of the gamma matrices. Applying the slash of a four-vector `v` to a Dirac
fermion and then transforming with an `SL(2, ℂ)` matrix `A` is the same as transforming first and
then applying the slash of the transformed vector `toLorentzGroup A • v`. -/
lemma rep_mul_gammaMatrix (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    rep A * gammaMatrix v = gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) * rep A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp only [LinearMap.toMatrix_mul, rep_toMatrix, gammaMatrix_toMatrix, submatrix_mul_equiv,
    fromBlocks_multiply, sum_minkowskiMatrix_smul_pauliMatrix, ← adjugate_sum_pauliSelfAdjoint',
    ← Lorentz.SL2C.mul_sum_pauliSelfAdjoint'_mul_conjTranspose]
  have hA : A.1⁻¹ = adjugate A.1 := by
    rw [Lorentz.SL2C.inverse_coe, SpecialLinearGroup.coe_inv]
  have hAA : A.1⁻¹ * A.1 = 1 := Matrix.nonsing_inv_mul _ (by simp)
  have hAA' : A.1ᴴ * (A.1⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, hAA, conjTranspose_one]
  congr 2
  · simp
  · simp only [Matrix.mul_assoc, hAA', Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  · simp only [adjugate_mul_distrib, ← adjugate_conjTranspose, ← hA, Matrix.mul_assoc, hAA,
      Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  · simp

/-- The Lorentz covariance of the gamma matrices in the textbook form `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸`,
for a four-vector `v` and an `SL(2, ℂ)` matrix `A`. Here the slash `v̸` is `gammaMatrix v`, and
the Lorentz transformation `Λ` is `toLorentzGroup A`. Its action `S(Λ)` on Dirac fermions is
`rep A`. The inverse `S(Λ)⁻¹` is `rep A⁻¹`, the action of the inverse matrix. -/
lemma rep_mul_gammaMatrix_mul_rep_inv (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    rep A * gammaMatrix v * rep A⁻¹ = gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) := by
  rw [rep_mul_gammaMatrix, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- The slash of a transformed four-vector, applied to a transformed Dirac fermion, is the
transform of the original slash applied to the original fermion. -/
lemma gammaMatrix_rep_apply (A : SL(2, ℂ)) (v : Lorentz.Vector) (u : Dirac) :
    gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) (rep A u) = rep A (gammaMatrix v u) := by
  rw [← mul_apply_eq_comp, ← rep_mul_gammaMatrix, mul_apply_eq_comp]

/-- The Lorentz covariance of the upper-index gamma matrices `γ^ν`, which are `gamma ν`. Take an
`SL(2, ℂ)` matrix `A` with Lorentz transformation `Λ`, which is `toLorentzGroup A`. Applying
`γ^ν` and then transforming with `rep A` is the same as transforming first and then applying the
sum over `μ` of `(Λ⁻¹).1 ν μ` times `γ^μ`. This is the textbook identity
`S(Λ) γ^ν S(Λ)⁻¹ = (Λ⁻¹)^ν_μ γ^μ`. -/
lemma rep_mul_gamma (A : SL(2, ℂ)) (ν : Fin 1 ⊕ Fin 3) :
    rep A * gamma ν =
      (∑ μ, (Lorentz.SL2C.toLorentzGroup A)⁻¹.1 ν μ • gamma μ) * rep A := by
  have hγ : gamma ν = minkowskiMatrix ν ν • gammaMatrix (Lorentz.Vector.basis ν) := by
    rw [gammaMatrix_basis, smul_smul, minkowskiMatrix.η_apply_mul_η_apply_diag, one_smul]
  rw [hγ, mul_smul_comm, rep_mul_gammaMatrix,
    Lorentz.Vector.smul_basis, map_sum, Finset.sum_mul, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.map_smul_of_tower, gammaMatrix_basis]
  simp only [LorentzGroup.inv_eq_dual, minkowskiMatrix.dual_apply, smul_mul_assoc, smul_smul]
  congr 1
  ring

end Dirac

end Fermion
