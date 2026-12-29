/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.PauliMatrices.Basic
/-!

# The spatial Pauli matrices and the Pauli vector

## i. Overview

The three spatial Pauli matrices `σ (Sum.inr i)`, introduced by Pauli (1927), are the spin
matrices of a spin one-half particle along the `x`, `y` and `z` axes, up to a factor of `ħ / 2`.
In this module we write them out. We show that each is traceless, and that the product of the
matrices of two axes, taken in cyclic order, is the imaginary unit times the matrix of the third
axis. Each Pauli matrix squares to the identity, so its cube is the matrix itself. This is what
sums the exponential series of a rotation or a boost of a spinor.

The Pauli vector `a⃗·σ⃗` of a real three-vector `a⃗` is the sum of the spatial Pauli matrices
weighted by the components of `a⃗`. It is `PauliMatrix.vectorMatrix`. We show that it is linear in
the three-vector, traceless and Hermitian, and that the Pauli vector of the unit vector along an
axis is the Pauli matrix of that axis.

Together with the identity, the Pauli vector writes a four-vector as a two by two complex matrix.
Contracting the components `v μ` of a four-vector with the four Pauli matrices `σ μ` gives the
time component `v (Sum.inl 0)` times the identity plus the Pauli vector of the spatial
components. Physicists write this matrix `v⁰ + v⃗·σ⃗`.

## ii. Key results

- `PauliMatrix.pauliMatrix_inr_zero`, `PauliMatrix.pauliMatrix_inr_one` and
  `PauliMatrix.pauliMatrix_inr_two` : the three spatial Pauli matrices written out.
- `PauliMatrix.trace_pauliMatrix_inr` : each spatial Pauli matrix is traceless.
- `PauliMatrix.pauliMatrix_inr_add_one_mul_inr_add_two` : the Pauli matrices of two axes, in
  cyclic order, multiply to the imaginary unit times the Pauli matrix of the third axis.
- `PauliMatrix.pauliMatrix_pow_three` : the cube of a Pauli matrix is the Pauli matrix.
- `PauliMatrix.vectorMatrix_eq_sum` : the Pauli vector as a sum over the axes.
- `PauliMatrix.vectorMatrix_zero`, `PauliMatrix.vectorMatrix_add`,
  `PauliMatrix.vectorMatrix_sub` and `PauliMatrix.vectorMatrix_smul` : the Pauli vector is linear
  in the three-vector.
- `PauliMatrix.vectorMatrix_single` : the Pauli vector of a unit vector is a Pauli matrix.
- `PauliMatrix.trace_vectorMatrix` : the Pauli vector is traceless.
- `PauliMatrix.conjTranspose_vectorMatrix` : the Pauli vector is Hermitian.
- `PauliMatrix.sum_pauliMatrix_eq_smul_one_add_vectorMatrix` : the matrix `v⁰ + v⃗·σ⃗` of a
  four-vector, written with the Pauli vector.

## iii. Table of contents

- A. The spatial Pauli matrices
- B. The Pauli vector of a three-vector
- C. The matrix of a four-vector

## iv. References

* W. Pauli, Zur Quantenmechanik des magnetischen Elektrons, Z. Phys. 43 (1927), 601–623,
  sections 2–3, pp. 604–608, the two-by-two spin matrices and their square and cyclic product
  relations. <https://doi.org/10.1007/BF01397326>. [ref: pauli_1927]
* Wikipedia, Pauli matrices, section Algebraic properties, for the products of two Pauli
  matrices. <https://en.wikipedia.org/wiki/Pauli_matrices#Algebraic_properties>.
  [ref: wikipedia_pauli_matrices]
* Wikipedia, Pauli matrices, section Pauli vectors, for the Pauli vector `a⃗·σ⃗` and, in its
  subsection Pauli 4-vector, for writing a four-vector with all four Pauli matrices.
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]

-/

@[expose] public section

open Matrix

namespace PauliMatrix

/-!

## A. The spatial Pauli matrices

-/

/-- The Pauli matrix of the `x` axis is `!![0, 1; 1, 0]`. -/
lemma pauliMatrix_inr_zero : σ (Sum.inr 0) = !![0, 1; 1, 0] := rfl

/-- The Pauli matrix of the `y` axis is `!![0, -I; I, 0]`, with `I` the imaginary unit. -/
lemma pauliMatrix_inr_one : σ (Sum.inr 1) = !![0, -Complex.I; Complex.I, 0] := rfl

/-- The Pauli matrix of the `z` axis is `!![1, 0; 0, -1]`. -/
lemma pauliMatrix_inr_two : σ (Sum.inr 2) = !![1, 0; 0, -1] := rfl

/-- The Pauli matrix of each spatial axis is traceless. -/
lemma trace_pauliMatrix_inr (i : Fin 3) : (σ (Sum.inr i)).trace = 0 := by
  fin_cases i <;> simp

/-- The Pauli matrices of the two axes that follow the axis `i` in the cyclic order `x, y, z`
multiply to the imaginary unit times the Pauli matrix of the axis `i`. -/
lemma pauliMatrix_inr_add_one_mul_inr_add_two (i : Fin 3) :
    σ (Sum.inr (i + 1)) * σ (Sum.inr (i + 2)) = Complex.I • σ (Sum.inr i) := by
  fin_cases i <;> simp [pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two]

/-- The cube of a Pauli matrix is the Pauli matrix itself, since its square is the identity. -/
lemma pauliMatrix_pow_three (μ : Fin 1 ⊕ Fin 3) : σ μ ^ 3 = σ μ := by
  rw [pow_succ, sq, pauliMatrix_mul_self, one_mul]

/-!

## B. The Pauli vector of a three-vector

-/

/-- The Pauli vector of a three-vector `a` is the sum over the axes `i` of the component `a i`
times the Pauli matrix of that axis. -/
lemma vectorMatrix_eq_sum (a : Fin 3 → ℝ) : vectorMatrix a = ∑ i, (a i : ℂ) • σ (Sum.inr i) :=
  rfl

/-- The Pauli vector of the zero three-vector is the zero matrix. -/
@[simp]
lemma vectorMatrix_zero : vectorMatrix 0 = 0 := by
  simp [vectorMatrix]

/-- The Pauli vector of a sum of two three-vectors is the sum of their Pauli vectors. -/
lemma vectorMatrix_add (a b : Fin 3 → ℝ) :
    vectorMatrix (a + b) = vectorMatrix a + vectorMatrix b := by
  simp [vectorMatrix, Finset.sum_add_distrib, add_smul]

/-- The Pauli vector of a difference of two three-vectors is the difference of their Pauli
vectors. -/
lemma vectorMatrix_sub (a b : Fin 3 → ℝ) :
    vectorMatrix (a - b) = vectorMatrix a - vectorMatrix b := by
  simp [vectorMatrix, Finset.sum_sub_distrib, sub_smul]

/-- Rescaling a three-vector by a real number rescales its Pauli vector by the same number. -/
lemma vectorMatrix_smul (r : ℝ) (a : Fin 3 → ℝ) :
    vectorMatrix (r • a) = (r : ℂ) • vectorMatrix a := by
  simp only [vectorMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- The Pauli vector of the unit three-vector along the axis `i` is the Pauli matrix of that
axis. -/
lemma vectorMatrix_single (i : Fin 3) : vectorMatrix (Pi.single i 1) = σ (Sum.inr i) := by
  simp [vectorMatrix, Pi.single_apply]

/-- The Pauli vector of a three-vector is traceless, since each spatial Pauli matrix is. -/
lemma trace_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a).trace = 0 := by
  simp [vectorMatrix, Matrix.trace_sum, trace_pauliMatrix_inr]

/-- The Pauli vector of a real three-vector is a Hermitian matrix, since each Pauli matrix is. -/
lemma conjTranspose_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a)ᴴ = vectorMatrix a := by
  simp [vectorMatrix, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    pauliMatrix_selfAdjoint]

/-!

## C. The matrix of a four-vector

-/

/-- Contracting the components `v μ` of a four-vector with the four Pauli matrices gives its time
component times the identity plus the Pauli vector of its spatial components. -/
lemma sum_pauliMatrix_eq_smul_one_add_vectorMatrix (v : Fin 1 ⊕ Fin 3 → ℝ) :
    ∑ μ, v μ • σ μ = v (Sum.inl 0) • 1 + vectorMatrix (fun i => v (Sum.inr i)) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pauliMatrix_inl_zero_eq_one, vectorMatrix, Complex.coe_smul]

end PauliMatrix
