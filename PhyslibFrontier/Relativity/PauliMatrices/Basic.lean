/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.PauliMatrices.Basic
/-!

# The Pauli vector

## i. Overview

Physlib's `PauliMatrix.vectorMatrix` is the Pauli vector `a⃗·σ⃗` of a real three-vector `a⃗`, the
sum of the spatial Pauli matrices weighted by the components of `a⃗`. With the identity Pauli
matrix it writes a four-vector as a two by two complex matrix.

In this module we record that the Pauli vector of the zero three-vector is zero. We also show that
contracting the components `v μ` of a four-vector with all four Pauli matrices `σ μ` gives `v⁰`
times the identity plus the Pauli vector of its spatial components, the matrix `v⁰ + v⃗·σ⃗`. With
Physlib's `vectorMatrix_sq` this gives the determinant of the matrix of a four-vector, in
`PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PauliMatrix`.

## ii. Key results

- `PauliMatrix.vectorMatrix_zero` : the Pauli vector of the zero three-vector is zero.
- `PauliMatrix.sum_pauliMatrix_eq_smul_one_add_vectorMatrix` : `v⁰ + v⃗·σ⃗` written with
  Physlib's Pauli vector `vectorMatrix`.

## iii. Table of contents

- A. The Pauli vector of a three-vector
- B. Contractions with four-vector components

## iv. References

* Wikipedia, Pauli matrices, section Pauli vectors, for the Pauli vector `a⃗·σ⃗` and, in its
  subsection Pauli 4-vector, for writing a four-vector with all four Pauli matrices.
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]

-/

@[expose] public section

namespace PauliMatrix

/-!

## A. The Pauli vector of a three-vector

-/

/-- Physlib's Pauli vector `a⃗·σ⃗` of the zero three-vector is the zero matrix. -/
@[simp]
lemma vectorMatrix_zero : vectorMatrix 0 = 0 := by
  simp [vectorMatrix]

/-!

## B. Contractions with four-vector components

-/

/-- The matrix `v⁰ + v⃗·σ⃗`, built from the components `v μ` of a four-vector, is `v⁰` times the
identity plus Physlib's Pauli vector `vectorMatrix` of the spatial components. -/
lemma sum_pauliMatrix_eq_smul_one_add_vectorMatrix (v : Fin 1 ⊕ Fin 3 → ℝ) :
    ∑ μ, v μ • σ μ = v (Sum.inl 0) • 1 + vectorMatrix (fun i => v (Sum.inr i)) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pauliMatrix_inl_zero_eq_one, vectorMatrix, Complex.coe_smul]

end PauliMatrix
