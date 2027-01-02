/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Dirac.GammaMatrices
public import PhyslibFrontier.Relativity.Fermions.Dirac.Basic
public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.SL2C.Basic
/-!

# Lorentz covariance and contractions of the gamma matrices

## i. Overview

Physlib's Clifford multiplication `Fermion.Dirac.gammaMatrix v` is the Dirac slash `v̸` of a
four-vector `v`, acting on Dirac fermions. Take a matrix `A` in `SL(2, ℂ)`. Four-vectors transform
with the Lorentz transformation `Λ`, which is `Lorentz.SL2C.toLorentzGroup A`. Dirac fermions
transform with `S(Λ)`, which is `Fermion.Dirac.rep A`. Its inverse `S(Λ)⁻¹` is `rep A⁻¹`. The gamma
matrices are Lorentz covariant. The transformed slash of a vector is the slash of the transformed
vector. This is the identity `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸`. Peskin and Schroeder, section 3.2, give it
for the gamma matrices themselves. It is the reason the Dirac equation takes the same form in every
inertial frame. For the upper-index gamma matrices `γ^ν`, which are `Fermion.Dirac.gamma ν`, it
reads `S(Λ) γ^ν S(Λ)⁻¹ = (Λ⁻¹)^ν_μ γ^μ`.

We prove it in the chiral basis. There, `rep A` has the blocks `A` and `(A⁻¹)ᴴ`, and
`gammaMatrix v` has the off-diagonal blocks `v⁰ - v⃗·σ⃗` and `v⁰ + v⃗·σ⃗`. The first block
transforms as `M ↦ A M Aᴴ`, by the definition of `toLorentzGroup`. The second is its adjugate, so
it transforms as `M ↦ (A⁻¹)ᴴ M A⁻¹`.

Finally, the anticommutation relations `{γ^μ, γ^ν} = 2 η^μν` turn a double contraction
`γ^μ γ^ν v_μν` with coefficients symmetric in `μ` and `ν` into the single sum
`η^μμ v_μμ`. With second derivatives as coefficients, this is the step `(γ^μ ∂_μ)² = ∂^μ ∂_μ`.
Peskin and Schroeder, section 3.2, use it to show that solutions of the Dirac equation obey the
Klein–Gordon equation.

In the chiral basis each upper-index gamma matrix `γ^μ` has two off-diagonal blocks. The upper
right block is the Pauli matrix `σ μ`, and the lower left block is `σ μ` times the diagonal entry
`minkowskiMatrix μ μ` of the metric. So `γ⁰` has the identity in both blocks, and a spatial `γ^i`
has `σ_i` and `-σ_i`. Products of gamma matrices then become products of Pauli matrices.

So `gamma (Sum.inl 0)`, the time gamma matrix, exchanges the left-handed and dual right-handed
components. For a fermion at rest, the Dirac equation therefore relates these two components.
Applying the time gamma matrix twice gives back the fermion. The time gamma matrix is the action of
parity on Dirac fermions. Parity,
`LorentzGroup.parity`, reverses the spatial part of a four-vector `v`. The slash of the
parity-reflected four-vector, applied to `γ⁰ u`, is `γ⁰ (v̸ u)`. Each upper-index gamma matrix
`γ^μ` commutes with `γ⁰` up to the sign `minkowskiMatrix μ μ` of the metric.

The slash of any four-vector exchanges the two Weyl components of a Dirac fermion, while the
chirality `γ⁵`, which is Physlib's `Fermion.Dirac.gamma5`, keeps each of them. It is minus one on
the left-handed and plus one on the dual right-handed component. So for a massless particle the
Dirac equation splits into two separate equations, one for each chirality. A left-handed fermion,
with `γ⁵ u = -u`, is one with no dual right-handed spinor. A right-handed one, with `γ⁵ u = u`,
has no left-handed spinor. Lorentz transformations act on the two Weyl components separately, so
they commute with `γ⁵` and keep the chirality of a fermion.

Physlib's Dirac fermions carry no topology, so derivatives and integrals of spinor fields are
taken in the chiral coordinates. The gamma matrices act on these coordinates through
`Fermion.Dirac.gammaCoordCLM`, and the chirality through `Fermion.Dirac.gamma5CoordCLE`. The time
gamma matrix, which is its own inverse, also acts through `Fermion.Dirac.gammaInlZeroCoordCLE`. On a
plane wave of four-momentum `k`, each derivative is a factor
proportional to a component of `k`. Here `ℏ` is the reduced Planck constant and `I` the imaginary
unit. With these factors, the Dirac operator `I ℏ γ^μ ∂_μ` becomes the slash `k̸`.

## ii. Key results

- `Fermion.Dirac.rep_mul_gammaMatrix` : the Lorentz covariance of the gamma matrices.
- `Fermion.Dirac.rep_mul_gammaMatrix_mul_rep_inv` : the covariance as a conjugation,
  `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸`.
- `Fermion.Dirac.gammaMatrix_rep_apply` : the slash of the transformed vector, applied to the
  transformed spinor, is the transform of the original slash applied to the original spinor.
- `Fermion.Dirac.gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis` : the upper-index gamma matrix
  is the slash of a basis vector, up to the sign of the metric.
- `Fermion.Dirac.rep_mul_gamma` : the Lorentz covariance of the upper-index gamma matrices.
- `Fermion.Dirac.sum_sum_gamma_mul_gamma_apply` : the contraction `γ^μ γ^ν v_μν` with symmetric
  coefficients is `η^μμ v_μμ`.
- `Fermion.Dirac.gamma_toMatrix_eq_fromBlocks` : the upper-index gamma matrices in chiral blocks.
- `Fermion.Dirac.gamma_inl_zero_apply` : the time gamma matrix exchanges the two Weyl components.
- `Fermion.Dirac.gamma_inl_zero_gamma_inl_zero_apply` : the time gamma matrix applied twice gives
  back the fermion.
- `Fermion.Dirac.gammaMatrix_apply_mk` : the slash exchanges the two Weyl components.
- `Fermion.Dirac.gammaMatrix_parity_smul_gamma_inl_zero_apply` : the time gamma matrix turns the
  slash of a four-vector into the slash of the parity-reflected four-vector.
- `Fermion.Dirac.gamma_gamma_inl_zero_apply` : each upper-index gamma matrix commutes with the
  time gamma matrix up to the sign of the metric.
- `Fermion.Dirac.gamma5_apply_mk` : the chirality is minus one on the left-handed and plus one on
  the dual right-handed component.
- `Fermion.Dirac.eq_one_or_eq_neg_one_of_gamma5_apply_eq_smul` : a Dirac fermion of definite
  chirality has chirality `1` or `-1`.
- `Fermion.Dirac.gamma5_apply_eq_neg_iff` : a left-handed Dirac fermion has no dual right-handed
  spinor.
- `Fermion.Dirac.rep_mul_gamma5_eq_gamma5_mul_rep` : Lorentz transformations keep the chirality.
- `Fermion.Dirac.gammaCoordCLM` : the gamma matrices acting on the chiral coordinates.
- `Fermion.Dirac.gamma5CoordCLE` : the chirality acting on the chiral coordinates.
- `Fermion.Dirac.gammaInlZeroCoordCLE` : the time gamma matrix acting on the chiral coordinates,
  as a continuous linear equivalence.
- `Fermion.Dirac.I_mul_smul_sum_smul_gamma_apply` : on a plane wave, the Dirac operator gives the
  slash of the four-momentum.

## iii. Table of contents

- A. Lorentz covariance
- B. Contraction with symmetric coefficients
- C. The gamma matrices in chiral blocks
- D. Action on the Weyl components
- E. The two chiralities
- F. The gamma matrices in chiral coordinates and on plane waves

## iv. References

* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  sections 2–3, eqs. (4) and (9), pp. 613–615, anticommuting Dirac matrices and relativistic
  covariance of the Dirac equation.
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=4>. [ref: dirac_1928]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for the action of `SL(2, ℂ)` on four-vectors written as Hermitian
  matrices.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]
* Wikipedia, Gamma matrices, section Physical structure, for the Lorentz covariance of the gamma
  matrices. <https://en.wikipedia.org/wiki/Gamma_matrices#Physical_structure>.
  [ref: wikipedia_gamma_matrices]
* Wikipedia, Gamma matrices, section Weyl (chiral) basis, for the off-diagonal blocks of the
  gamma matrices, which exchange the Weyl components, and for `γ⁵` being minus one on the
  left-handed and plus one on the right-handed components. <https://en.wikipedia.org/wiki/Gamma_matrices#Weyl_(chiral)_basis>.
  [ref: wikipedia_gamma_matrices]
* Wikipedia, Dirac equation, section Plane wave solutions, for acting twice with the Dirac
  operator to obtain the Klein–Gordon equation for each component of the spinor.
  <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>.
  [ref: wikipedia_dirac_equation]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.2, for the Lorentz
  covariance of the gamma matrices, and for the Klein–Gordon equation as a consequence of the Dirac
  equation. [ref: peskin_schroeder_qft]
* Steane, An introduction to spinors, section I, the spinor summary, for the two parts of a Dirac
  spinor swapping over under parity, and for the parity invariance of the Dirac equation.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S1>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open Matrix MatrixGroups PauliMatrix

/-!

## A. Lorentz covariance

-/

/-- The Lorentz covariance of the gamma matrices. Applying the slash of a four-vector `v` to a Dirac
fermion and then transforming with an `SL(2, ℂ)` matrix `A` is the same as transforming first and
then applying the slash of the transformed vector `toLorentzGroup A • v`. -/
lemma rep_mul_gammaMatrix (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    rep A * gammaMatrix v = gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) * rep A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp only [LinearMap.toMatrix_mul, rep_toMatrix, gammaMatrix_toMatrix, submatrix_mul_equiv,
    fromBlocks_multiply, sum_minkowskiMatrix_smul_pauliMatrix,
    ← Lorentz.Vector.toHermitianMatrix_apply, ← Lorentz.Vector.adjugate_toHermitianMatrix,
    ← Lorentz.SL2C.mul_toHermitianMatrix_mul_conjTranspose]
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

/-- The Lorentz covariance of the gamma matrices as a conjugation, `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸`,
for a four-vector `v` and an `SL(2, ℂ)` matrix `A`. Here the slash `v̸` is `gammaMatrix v`, and
the Lorentz transformation `Λ` is `toLorentzGroup A`. Its action `S(Λ)` on Dirac fermions is
`rep A`. The inverse `S(Λ)⁻¹` is `rep A⁻¹`, the action of the inverse matrix. Peskin and
Schroeder, section 3.2, give this identity for the gamma matrices themselves. -/
lemma rep_mul_gammaMatrix_mul_rep_inv (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    rep A * gammaMatrix v * rep A⁻¹ = gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) := by
  rw [rep_mul_gammaMatrix, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- The slash of a transformed four-vector, applied to a transformed Dirac fermion, is the
transform of the original slash applied to the original fermion. -/
lemma gammaMatrix_rep_apply (A : SL(2, ℂ)) (v : Lorentz.Vector) (u : Dirac) :
    gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) (rep A u) = rep A (gammaMatrix v u) := by
  rw [← mul_apply_eq_comp, ← rep_mul_gammaMatrix, mul_apply_eq_comp]

/-- The upper-index gamma matrix `γ^μ`, which is `gamma μ`, is the diagonal entry
`minkowskiMatrix μ μ` of the metric times the slash of the basis four-vector of the axis `μ`.
Raising the index of `γ_μ` only changes the sign of the spatial gamma matrices. -/
lemma gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis (μ : Fin 1 ⊕ Fin 3) :
    gamma μ = minkowskiMatrix μ μ • gammaMatrix (Lorentz.Vector.basis μ) := by
  rw [gammaMatrix_basis, smul_smul, minkowskiMatrix.η_apply_mul_η_apply_diag, one_smul]

/-- The Lorentz covariance of the upper-index gamma matrices `γ^ν`, which are `gamma ν`. Take an
`SL(2, ℂ)` matrix `A` with Lorentz transformation `Λ`, which is `toLorentzGroup A`. Applying
`γ^ν` and then transforming with `rep A` is the same as transforming first and then applying the
sum over `μ` of `(Λ⁻¹).1 ν μ` times `γ^μ`. This is the identity
`S(Λ) γ^ν S(Λ)⁻¹ = (Λ⁻¹)^ν_μ γ^μ` of the Wikipedia article Gamma matrices, section Physical
structure. -/
lemma rep_mul_gamma (A : SL(2, ℂ)) (ν : Fin 1 ⊕ Fin 3) :
    rep A * gamma ν =
      (∑ μ, (Lorentz.SL2C.toLorentzGroup A)⁻¹.1 ν μ • gamma μ) * rep A := by
  rw [gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis, mul_smul_comm, rep_mul_gammaMatrix,
    Lorentz.Vector.smul_basis, map_sum, Finset.sum_mul, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.map_smul_of_tower, gammaMatrix_basis]
  simp only [LorentzGroup.inv_eq_dual, minkowskiMatrix.dual_apply, smul_mul_assoc, smul_smul]
  congr 1
  ring

/-!

## B. Contraction with symmetric coefficients

-/

/-- The contraction `γ^μ γ^ν v_μν` of the upper-index gamma matrices `γ^μ`, which are `gamma μ`,
with a family of Dirac spinors `v μ ν` that is symmetric in its two indices. It is the sum over
`μ` of `minkowskiMatrix μ μ` times `v μ μ`, by the anticommutation relations
`{γ^μ, γ^ν} = 2 η^μν`. Applied to the second derivatives of a spinor field, it says that the
square of the Dirac operator is a multiple of the d'Alembertian. -/
lemma sum_sum_gamma_mul_gamma_apply {v : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → Dirac}
    (hv : ∀ μ ν, v μ ν = v ν μ) :
    ∑ μ, ∑ ν, (gamma μ * gamma ν) (v μ ν) = ∑ μ, (minkowskiMatrix μ μ : ℂ) • v μ μ := by
  have hswap : ∑ μ, ∑ ν, (gamma μ * gamma ν) (v μ ν) =
      ∑ μ, ∑ ν, (gamma ν * gamma μ) (v μ ν) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hv]
  refine smul_right_injective Dirac (two_ne_zero (α := ℂ)) ?_
  simp only
  rw [two_smul]
  nth_rw 2 [hswap]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  simp only [← LinearMap.add_apply, gamma_anticomm]
  rw [Fintype.sum_eq_single μ fun ν h => by
    simp [minkowskiMatrix.off_diag_zero (Ne.symm h)]]
  simp only [LinearMap.smul_apply, one_apply_eq_self, smul_smul]

/-!

## C. The gamma matrices in chiral blocks

-/

/-- In the chiral basis, the upper-index gamma matrix `γ^μ`, which is `gamma μ`, has two
off-diagonal `2 × 2` blocks. The upper right block is the Pauli matrix `σ μ`. The lower left block
is `minkowskiMatrix μ μ` times `σ μ`. -/
lemma gamma_toMatrix_eq_fromBlocks (μ : Fin 1 ⊕ Fin 3) :
    LinearMap.toMatrix chiralBasis chiralBasis (gamma μ) =
      (fromBlocks 0 (σ μ) ((minkowskiMatrix μ μ : ℂ) • σ μ) 0).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm := by
  have h1 : ∑ ν, (minkowskiMatrix ν ν * Lorentz.Vector.basis μ ν) • σ ν =
      minkowskiMatrix μ μ • σ μ := by
    simp [Lorentz.Vector.basis_apply]
  have h2 : ∑ ν, Lorentz.Vector.basis μ ν • σ ν = σ μ := by
    simp [Lorentz.Vector.basis_apply]
  rw [gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis, ← Complex.coe_smul, map_smul,
    gammaMatrix_toMatrix, h1, h2]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (i | i) (j | j) <;> simp
  rw [← mul_assoc, ← Complex.ofReal_mul, minkowskiMatrix.η_apply_mul_η_apply_diag,
    Complex.ofReal_one, one_mul]

/-!

## D. Action on the Weyl components

-/

/-- The time gamma matrix `gamma (Sum.inl 0)` exchanges the components of the left-handed and the
dual right-handed spinor of a Dirac fermion. -/
lemma gamma_inl_zero_apply (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    gamma (Sum.inl 0) ⟨ψ, χ⟩ = ⟨⟨χ.val⟩, ⟨ψ.val⟩⟩ := by
  rw [apply_mk_of_toMatrix_eq_fromBlocks (gamma_toMatrix_eq_fromBlocks _)]
  simp [minkowskiMatrix.inl_0_inl_0, pauliMatrix_inl_zero_eq_one]

/-- The time gamma matrix `gamma (Sum.inl 0)`, applied twice to a Dirac fermion, gives back the
fermion. -/
lemma gamma_inl_zero_gamma_inl_zero_apply (u : Dirac) :
    gamma (Sum.inl 0) (gamma (Sum.inl 0) u) = u := by
  obtain ⟨⟨ψ⟩, ⟨χ⟩⟩ := u
  rw [gamma_inl_zero_apply, gamma_inl_zero_apply]

/-- The slash `v̸` of a four-vector `v`, which is `gammaMatrix v`, exchanges the two Weyl
components of a Dirac fermion. The new left-handed spinor is the matrix
`∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ` applied to the dual right-handed spinor. The new dual
right-handed spinor is the matrix `∑ μ, v μ • σ μ` applied to the left-handed spinor. For a
massless particle the Dirac equation `v̸ u = 0` therefore splits into one equation for each Weyl
component. -/
lemma gammaMatrix_apply_mk (v : Lorentz.Vector) (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    gammaMatrix v ⟨ψ, χ⟩ =
      ⟨⟨(∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ) *ᵥ χ.val⟩, ⟨(∑ μ, v μ • σ μ) *ᵥ ψ.val⟩⟩ := by
  rw [apply_mk_of_toMatrix_eq_fromBlocks (gammaMatrix_toMatrix v), zero_mulVec, zero_mulVec,
    zero_add, add_zero]

/-- The slash of the parity-reflected four-vector, applied to `γ⁰ u`, is `γ⁰` applied to the
slash `v̸ u`. Here `v` is the four-vector, `u` the Dirac fermion and `γ⁰` the time gamma matrix
`gamma (Sum.inl 0)`. -/
lemma gammaMatrix_parity_smul_gamma_inl_zero_apply (v : Lorentz.Vector) (u : Dirac) :
    gammaMatrix ((LorentzGroup.parity : LorentzGroup 3) • v) (gamma (Sum.inl 0) u) =
      gamma (Sum.inl 0) (gammaMatrix v u) := by
  obtain ⟨ψ, χ⟩ := u
  have hv (μ : Fin 1 ⊕ Fin 3) : minkowskiMatrix μ μ * (minkowskiMatrix μ μ * v μ) = v μ := by
    rw [← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]
  simp only [gamma_inl_zero_apply, gammaMatrix_apply_mk, LorentzGroup.parity_smul_apply, hv]

/-- The upper-index gamma matrix `gamma μ` commutes with the time gamma matrix
`gamma (Sum.inl 0)` up to the sign `minkowskiMatrix μ μ` of the metric. -/
lemma gamma_gamma_inl_zero_apply (μ : Fin 1 ⊕ Fin 3) (u : Dirac) :
    gamma μ (gamma (Sum.inl 0) u) =
      (minkowskiMatrix μ μ : ℂ) • gamma (Sum.inl 0) (gamma μ u) := by
  rcases μ with μ | i
  · obtain rfl : μ = 0 := Subsingleton.elim _ _
    rw [minkowskiMatrix.inl_0_inl_0, Complex.ofReal_one, one_smul]
  · rw [← mul_apply_eq_comp, gamma_mul_gamma_of_ne Sum.inr_ne_inl, minkowskiMatrix.inr_i_inr_i,
      LinearMap.neg_apply, mul_apply_eq_comp, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- The chirality `γ⁵`, which is `gamma5`, is minus one on the left-handed component of a Dirac
fermion and plus one on its dual right-handed component. -/
lemma gamma5_apply_mk (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    gamma5 ⟨ψ, χ⟩ = ⟨-ψ, χ⟩ := by
  apply chiralBasis.repr.injective
  ext i
  rw [← LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis, gamma5_toMatrix,
    chiralBasis_repr_mk, chiralBasis_repr_mk]
  fin_cases i <;> simp [mulVec, dotProduct, diagonal]

/-!

## E. The two chiralities

-/

/-- Applying the chirality `γ⁵`, which is `gamma5`, twice gives back the Dirac fermion `u`, since
`γ⁵` squares to the identity (Physlib's `gamma5_mul_self`). -/
@[simp]
lemma gamma5_gamma5_apply (u : Dirac) : gamma5 (gamma5 u) = u := by
  rw [← mul_apply_eq_comp, gamma5_mul_self, one_apply_eq_self]

/-- A Dirac fermion of definite chirality is either right-handed or left-handed. Let `u` be a
nonzero Dirac fermion with `γ⁵ u = a u`, where `γ⁵` is the chirality `gamma5` and `a` a complex
number. Then `a` is `1` or `-1`, since `γ⁵` squares to the identity (Physlib's
`gamma5_mul_self`). -/
lemma eq_one_or_eq_neg_one_of_gamma5_apply_eq_smul {u : Dirac} (hu : u ≠ 0) {a : ℂ}
    (h : gamma5 u = a • u) : a = 1 ∨ a = -1 := by
  have h' := congrArg gamma5 h
  rw [gamma5_gamma5_apply, map_smul, h, smul_smul] at h'
  have h2 : (a * a - 1) • u = 0 := by
    rw [sub_smul, one_smul, ← h', sub_self]
  exact mul_self_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hu))

/-- A left-handed Dirac fermion has no dual right-handed part. The chirality `γ⁵`, which is
`gamma5`, sends a Dirac fermion `u` to `-u` exactly when the dual right-handed spinor of `u` is
zero. -/
lemma gamma5_apply_eq_neg_iff (u : Dirac) : gamma5 u = -u ↔ u.dualRight = 0 := by
  obtain ⟨ψ, χ⟩ := u
  have := HasUniqueDiv.of_isTorsionFree ℂ DualRightHandedWeyl
  rw [gamma5_apply_mk, neg_mk, Dirac.mk.injEq]
  exact ⟨fun h => self_eq_neg.mp h.2, fun (h : χ = 0) => ⟨rfl, by rw [h, neg_zero]⟩⟩

/-- A right-handed Dirac fermion has no left-handed part. The chirality `γ⁵`, which is `gamma5`,
leaves a Dirac fermion `u` unchanged exactly when the left-handed spinor of `u` is zero. -/
lemma gamma5_apply_eq_self_iff (u : Dirac) : gamma5 u = u ↔ u.left = 0 := by
  obtain ⟨ψ, χ⟩ := u
  have := HasUniqueDiv.of_isTorsionFree ℂ LeftHandedWeyl
  rw [gamma5_apply_mk, Dirac.mk.injEq]
  exact ⟨fun h => neg_eq_self.mp h.1, fun (h : ψ = 0) => ⟨by rw [h, neg_zero], rfl⟩⟩

/-- Lorentz transformations keep the chirality of a Dirac fermion. Take an `SL(2, ℂ)` matrix `A`.
The product `rep A * gamma5` applies the chirality `γ⁵`, which is `gamma5`, and then the Lorentz
transformation `rep A`. It equals `gamma5 * rep A`, which applies them in the opposite order. The
reason is that `rep A` acts on the two Weyl components separately, while `γ⁵` only changes the
sign of the left-handed one. -/
lemma rep_mul_gamma5_eq_gamma5_mul_rep (A : SL(2, ℂ)) : rep A * gamma5 = gamma5 * rep A := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨ψ, χ⟩ := u
  rw [mul_apply_eq_comp, mul_apply_eq_comp, gamma5_apply_mk, rep_apply_mk, rep_apply_mk,
    gamma5_apply_mk, map_neg]

/-!

## F. The gamma matrices in chiral coordinates and on plane waves

-/

/-- The upper-index gamma matrix `γ^μ`, which is `gamma μ`, acting on the chiral coordinates of
Dirac fermions, as a continuous linear map of `Fin 4 → ℂ`. Physlib's Dirac fermions carry no
topology. So derivatives and integrals of spinor fields are taken in the chiral coordinates, and
the gamma matrices are moved through them in this form. -/
noncomputable def gammaCoordCLM (μ : Fin 1 ⊕ Fin 3) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    (chiralBasis.equivFun.toLinearMap ∘ₗ gamma μ ∘ₗ chiralBasis.equivFun.symm.toLinearMap)

/-- The gamma matrix `γ^μ` acts on the chiral coordinates `w` by turning them into a Dirac
fermion, applying `gamma μ`, and taking the chiral coordinates again. -/
lemma gammaCoordCLM_apply (μ : Fin 1 ⊕ Fin 3) (w : Fin 4 → ℂ) :
    gammaCoordCLM μ w = chiralBasis.equivFun (gamma μ (chiralBasis.equivFun.symm w)) := rfl

/-- Applying the gamma matrix `γ^μ` to the Dirac fermion with chiral coordinates `w` gives the
Dirac fermion with chiral coordinates `gammaCoordCLM μ w`. -/
lemma gamma_chiralBasis_equivFun_symm (μ : Fin 1 ⊕ Fin 3) (w : Fin 4 → ℂ) :
    gamma μ (chiralBasis.equivFun.symm w) = chiralBasis.equivFun.symm (gammaCoordCLM μ w) := by
  rw [gammaCoordCLM_apply, LinearEquiv.symm_apply_apply]

/-- The time gamma matrix `γ⁰`, which is `gamma (Sum.inl 0)`, acting on the chiral coordinates of
Dirac fermions, as a continuous linear equivalence of `Fin 4 → ℂ`. It is its own inverse. It is
the action of parity on Dirac fermions, and in this form it is moved through integrals of spinor
fields. -/
noncomputable def gammaInlZeroCoordCLE : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) :=
  (chiralBasis.equivFun.symm ≪≫ₗ LinearEquiv.ofLinearMap (gamma (Sum.inl 0)) (gamma (Sum.inl 0))
    gamma_inl_zero_mul_self gamma_inl_zero_mul_self ≪≫ₗ
      chiralBasis.equivFun).toContinuousLinearEquiv

lemma gammaInlZeroCoordCLE_apply (w : Fin 4 → ℂ) :
    gammaInlZeroCoordCLE w =
      chiralBasis.equivFun (gamma (Sum.inl 0) (chiralBasis.equivFun.symm w)) := by
  rw [gammaInlZeroCoordCLE, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap]

lemma gamma_inl_zero_chiralBasis_equivFun_symm (w : Fin 4 → ℂ) :
    gamma (Sum.inl 0) (chiralBasis.equivFun.symm w) =
      chiralBasis.equivFun.symm (gammaInlZeroCoordCLE w) := by
  rw [gammaInlZeroCoordCLE_apply, LinearEquiv.symm_apply_apply]

/-- The chirality `γ⁵`, which is `gamma5`, acting on the chiral coordinates of Dirac fermions, as a
continuous linear equivalence of `Fin 4 → ℂ`. It is its own inverse, by `gamma5_mul_self`. Like
the gamma matrices in `gammaCoordCLM`, it is moved through integrals of spinor fields in this
form. -/
noncomputable def gamma5CoordCLE : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) :=
  (chiralBasis.equivFun.symm ≪≫ₗ LinearEquiv.ofLinearMap gamma5 gamma5 gamma5_mul_self
    gamma5_mul_self ≪≫ₗ chiralBasis.equivFun).toContinuousLinearEquiv

/-- The chirality acts on the chiral coordinates `w` by turning them into a Dirac fermion,
applying `gamma5`, and taking the chiral coordinates again. -/
lemma gamma5CoordCLE_apply (w : Fin 4 → ℂ) :
    gamma5CoordCLE w = chiralBasis.equivFun (gamma5 (chiralBasis.equivFun.symm w)) := by
  rw [gamma5CoordCLE, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap]

/-- Applying the chirality `gamma5` to the Dirac fermion with chiral coordinates `w` gives the
Dirac fermion with chiral coordinates `gamma5CoordCLE w`. -/
lemma gamma5_chiralBasis_equivFun_symm (w : Fin 4 → ℂ) :
    gamma5 (chiralBasis.equivFun.symm w) = chiralBasis.equivFun.symm (gamma5CoordCLE w) := by
  rw [gamma5CoordCLE_apply, LinearEquiv.symm_apply_apply]

lemma differentiable_chiralBasis_equivFun_gamma5 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E → Dirac} (hψ : Differentiable ℝ fun y => chiralBasis.equivFun (ψ y)) :
    Differentiable ℝ fun y => chiralBasis.equivFun (gamma5 (ψ y)) := by
  let G : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    (gamma5CoordCLE : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)).restrictScalars ℝ
  have h : (fun y => chiralBasis.equivFun (gamma5 (ψ y))) =
      G ∘ fun y => chiralBasis.equivFun (ψ y) := by
    funext y
    simp only [G, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, gamma5CoordCLE_apply, LinearEquiv.symm_apply_apply]
  exact h ▸ G.differentiable.comp hψ

/-- The Dirac operator on a plane wave gives the slash of its four-momentum `k`. Let `ℏ` be the
reduced Planck constant, nonzero, and let `I` be the imaginary unit. On the plane wave of `k`, the
derivative along the coordinate `μ` is the factor `-(I / ℏ) * (minkowskiMatrix μ μ * k μ)`. Put
these factors in place of the derivatives in the Dirac operator `I ℏ γ^μ ∂_μ`. Applied to the
spinor `u`, this gives `gammaMatrix k u`, the slash `k̸` applied to `u`. -/
lemma I_mul_smul_sum_smul_gamma_apply {ℏ : ℝ} (hℏ : ℏ ≠ 0) (k : Lorentz.Vector) (u : Dirac) :
    (Complex.I * ℏ) • ∑ μ, (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * k μ : ℝ)) • gamma μ u =
      gammaMatrix k u := by
  rw [gammaMatrix_eq_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.smul_apply, smul_smul, ← Complex.coe_smul]
  congr 1
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  field_simp
  rw [Complex.I_sq]
  ring

end Dirac

end Fermion
