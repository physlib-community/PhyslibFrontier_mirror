/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.PauliMatrices.SelfAdjoint
/-!

# The covariant Pauli matrices

## i. Overview

Physlib's `PauliMatrix.pauliSelfAdjoint'` gives the Pauli matrices with a lower spacetime index.
It is the basis used to write a four-vector as a self-adjoint matrix. Lowering the index with the
mostly minus metric flips the sign of the spatial matrices. In this module we record that the
time one is the identity Pauli matrix `σ (Sum.inl 0)`, and the spatial ones are the negatives of
the Pauli matrices `σ (Sum.inr i)`. This lets results about the
action of `SL(2, ℂ)` on four-vectors be stated with the familiar Pauli matrices.

Contracting the components `v μ` of a four-vector with the covariant Pauli matrices gives the
Hermitian matrix `∑ μ, v μ • (pauliSelfAdjoint' μ).1`, which is `v⁰ - v⃗·σ⃗`. Its adjugate is
`∑ μ, v μ • σ μ`, which is `v⁰ + v⃗·σ⃗`. These two matrices are the off-diagonal blocks of
Clifford multiplication `Fermion.Dirac.gammaMatrix` in the chiral basis.

The matrix `v⁰ - v⃗·σ⃗` is `v⁰` times the identity minus Physlib's Pauli vector `vectorMatrix` of
the spatial components. With Physlib's `vectorMatrix_sq` this gives the square and the
determinant of the matrix of a four-vector, in
`PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.ToHermitianMatrix`.

## ii. Key results

- `PauliMatrix.pauliBasis'_apply` : Physlib's basis `pauliBasis'` is made of the covariant Pauli
  matrices.
- `PauliMatrix.pauliSelfAdjoint'_inl_val` : the covariant Pauli matrix of the time direction is
  the identity Pauli matrix.
- `PauliMatrix.pauliSelfAdjoint'_inr_val` : the covariant Pauli matrix of a spatial axis is minus
  the Pauli matrix of that axis.
- `PauliMatrix.adjugate_sum_pauliSelfAdjoint'` : the adjugate of `v⁰ - v⃗·σ⃗` is `v⁰ + v⃗·σ⃗`.
- `PauliMatrix.sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix` : `v⁰ - v⃗·σ⃗` written with
  Physlib's Pauli vector `vectorMatrix`.

## iii. Table of contents

- A. The covariant Pauli matrices
- B. Contractions with four-vector components
- C. The Pauli vector

## iv. References

* Wikipedia, Gamma matrices, section Weyl (chiral) basis, for `v⁰ ± v⃗·σ⃗` as the off-diagonal
  blocks of the gamma matrices contracted with a four-vector.
  <https://en.wikipedia.org/wiki/Gamma_matrices#Weyl_(chiral)_basis>.
  [ref: wikipedia_gamma_matrices]

-/

@[expose] public section

namespace PauliMatrix

/-!

## A. The covariant Pauli matrices

-/

/-- The covariant Pauli matrix of the time direction is the identity Pauli matrix `σ (Sum.inl 0)`,
because lowering the time index with the mostly minus metric keeps its sign. -/
lemma pauliSelfAdjoint'_inl_val : (pauliSelfAdjoint' (Sum.inl 0)).1 = σ (Sum.inl 0) := rfl

/-- The basis `pauliBasis'` of Hermitian matrices, used to write a four-vector as a matrix, is made
of the covariant Pauli matrices. -/
lemma pauliBasis'_apply (μ : Fin 1 ⊕ Fin 3) : pauliBasis' μ = pauliSelfAdjoint' μ :=
  Module.Basis.mk_apply _ _ μ

/-- The covariant Pauli matrix of a spatial axis is minus the Pauli matrix of that axis, because
lowering a spatial index with the mostly minus metric flips its sign. -/
lemma pauliSelfAdjoint'_inr_val (i : Fin 3) :
    (pauliSelfAdjoint' (Sum.inr i)).1 = -σ (Sum.inr i) := by
  fin_cases i <;> rfl

/-!

## B. Contractions with four-vector components

-/

/-- Contracting the lowered components `minkowskiMatrix μ μ * v μ` of a four-vector with the Pauli
matrices gives the same matrix `v⁰ - v⃗·σ⃗` as contracting its components `v μ` with the covariant
Pauli matrices. -/
lemma sum_minkowskiMatrix_smul_pauliMatrix (v : Fin 1 ⊕ Fin 3 → ℝ) :
    ∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ = ∑ μ, v μ • (pauliSelfAdjoint' μ).1 := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  rcases μ with μ | μ
  · fin_cases μ
    simp [minkowskiMatrix.inl_0_inl_0, pauliSelfAdjoint'_inl_val]
  · simp [minkowskiMatrix.inr_i_inr_i, pauliSelfAdjoint'_inr_val]

/-- The adjugate of the matrix `v⁰ - v⃗·σ⃗`, built from the components `v μ` of a four-vector, is
`v⁰ + v⃗·σ⃗`. -/
lemma adjugate_sum_pauliSelfAdjoint' (v : Fin 1 ⊕ Fin 3 → ℝ) :
    Matrix.adjugate (∑ μ, v μ • (pauliSelfAdjoint' μ).1) = ∑ μ, v μ • σ μ := by
  have hadj (M : Matrix (Fin 2) (Fin 2) ℂ) : M.adjugate = M.trace • 1 - M := by
    rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hadj]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pauliSelfAdjoint'_inl_val, pauliSelfAdjoint'_inr_val, Fin.sum_univ_three, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_neg, pauliMatrix_inl_zero_eq_one, Matrix.trace_one,
    trace_σ1, trace_σ2, trace_σ3, smul_neg, Fin.isValue, Fintype.card_fin, Nat.cast_ofNat,
    Complex.real_smul, smul_zero, neg_zero, add_zero]
  module

/-!

## C. The Pauli vector

-/

/-- The matrix `v⁰ - v⃗·σ⃗` of a four-vector, built from its components `v μ`, is `v⁰` times the
identity minus Physlib's Pauli vector `vectorMatrix` of the spatial components. -/
lemma sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix (v : Fin 1 ⊕ Fin 3 → ℝ) :
    ∑ μ, v μ • (pauliSelfAdjoint' μ).1 =
      v (Sum.inl 0) • 1 - vectorMatrix (fun i => v (Sum.inr i)) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pauliSelfAdjoint'_inl_val, pauliSelfAdjoint'_inr_val, pauliMatrix_inl_zero_eq_one, vectorMatrix,
    smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg, Complex.coe_smul]

end PauliMatrix
