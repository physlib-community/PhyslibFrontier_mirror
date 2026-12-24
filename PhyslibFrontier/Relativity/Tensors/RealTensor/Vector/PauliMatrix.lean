/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# The matrix of a four-vector

## i. Overview

In 3+1 dimensions a four-vector `v` can be written as a two by two complex matrix. Contracting
its components `v μ` with the covariant Pauli matrices `pauliSelfAdjoint' μ` gives
`V = ∑ μ, v μ • (pauliSelfAdjoint' μ).1`, which is `v⁰ - v⃗·σ⃗`. Here `v⁰` is the time component
of `v`. The group `SL(2, ℂ)`, the double cover of the restricted Lorentz group, acts on these
matrices by `V ↦ A V Aᴴ`.

The matrix depends linearly on the four-vector. We bundle it as the real-linear map
`toHermitianMatrix`. This is the form needed to differentiate the matrix along a curve of
four-vectors, for example along `t ↦ exp(t X) v` for a Lorentz generator `X`.

In this module we record the basic algebra of this matrix. It is Hermitian, because the
components of a four-vector are real. Different four-vectors give different matrices. The
determinant of `V` is the Minkowski square `⟪v, v⟫ₘ`, and its trace is `2 v⁰`. So `V` obeys the
Cayley–Hamilton identity `V * V = 2 v⁰ V - ⟪v, v⟫ₘ • 1`. For a timelike four-vector, dividing
`V` by `√⟪v, v⟫ₘ` gives a matrix of determinant one, an element of `SL(2, ℂ)`.

These facts give the boost from rest to a four-momentum as an explicit `SL(2, ℂ)` matrix,
`Lorentz.ISL2C.standardBoost`.

## ii. Key results

- `Lorentz.Vector.toHermitianMatrix` : the matrix `v⁰ - v⃗·σ⃗` of a four-vector `v`, as a linear
  map.
- `Lorentz.Vector.conjTranspose_sum_pauliSelfAdjoint'` : the matrix `v⁰ - v⃗·σ⃗` is Hermitian.
- `Lorentz.Vector.sum_pauliSelfAdjoint'_injective` : a four-vector is determined by its matrix.
- `Lorentz.Vector.sum_pauliSelfAdjoint'_mul_self` : the Cayley–Hamilton identity for
  `v⁰ - v⃗·σ⃗`.
- `Lorentz.Vector.det_sum_pauliSelfAdjoint'` : the determinant of `v⁰ - v⃗·σ⃗` is `⟪v, v⟫ₘ`.
- `Lorentz.Vector.det_inv_sqrt_smul_sum_pauliSelfAdjoint'` : for a timelike four-vector `v`, the
  matrix `v⁰ - v⃗·σ⃗` divided by `√⟪v, v⟫ₘ` has determinant one.

## iii. Table of contents

- A. The matrix of a four-vector
- B. The matrix is Hermitian and determines the four-vector
- C. The square and the determinant of the matrix

## iv. References

* Steane, An introduction to spinors, section III, equation (38), a four-vector written as a
  Hermitian matrix, whose determinant is its Minkowski square.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E38>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open PauliMatrix Matrix

/-!

## A. The matrix of a four-vector

-/

/-- The Hermitian matrix `v⁰ - v⃗·σ⃗` of a four-vector `v`, as a real-linear map. It contracts the
components `v μ` with the covariant Pauli matrices `pauliSelfAdjoint' μ`. Bundling it as a linear
map lets one differentiate the matrix along a curve of four-vectors. -/
noncomputable def toHermitianMatrix : Vector 3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := ∑ μ, v μ • (pauliSelfAdjoint' μ).1
  map_add' v w := by
    simp only [apply_add, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [apply_smul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The matrix of a four-vector `v` is `∑ μ, v μ • (pauliSelfAdjoint' μ).1`, which is
`v⁰ - v⃗·σ⃗`. The lemmas below are stated with this sum. -/
@[simp]
lemma toHermitianMatrix_apply (v : Vector 3) :
    toHermitianMatrix v = ∑ μ, v μ • (pauliSelfAdjoint' μ).1 := rfl

/-- The matrix of the basis four-vector of the direction `μ` is the covariant Pauli matrix
`pauliSelfAdjoint' μ`. So the time basis vector gives the identity, and the spatial basis vector of
the axis `i` gives minus the Pauli matrix `σ_i`. -/
lemma toHermitianMatrix_basis (μ : Fin 1 ⊕ Fin 3) :
    toHermitianMatrix (basis μ) = (pauliSelfAdjoint' μ).1 := by
  simp [basis_apply]

/-!

## B. The matrix is Hermitian and determines the four-vector

-/

/-- The matrix `v⁰ - v⃗·σ⃗` of a four-vector `v` is Hermitian, because the components of `v` are
real and the covariant Pauli matrices are Hermitian. -/
lemma conjTranspose_sum_pauliSelfAdjoint' (v : Vector 3) :
    (∑ μ, v μ • (pauliSelfAdjoint' μ).1)ᴴ = ∑ μ, v μ • (pauliSelfAdjoint' μ).1 := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, ← Matrix.star_eq_conjTranspose,
    selfAdjoint.mem_iff.mp (pauliSelfAdjoint' μ).2]

/-- A four-vector is determined by its matrix `v⁰ - v⃗·σ⃗`, since the covariant Pauli matrices
are linearly independent. -/
lemma sum_pauliSelfAdjoint'_injective :
    Function.Injective fun v : Vector 3 => ∑ μ, v μ • (pauliSelfAdjoint' μ).1 := by
  intro v w h
  have hg : ∑ μ, (v μ - w μ) • pauliSelfAdjoint' μ = 0 := by
    apply Subtype.ext
    simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h
  refine ext_of_apply fun μ => sub_eq_zero.mp ?_
  exact Fintype.linearIndependent_iff.mp pauliSelfAdjoint'_linearly_independent _ hg μ

/-!

## C. The square and the determinant of the matrix

-/

/-- The Cayley–Hamilton identity for the matrix `V = v⁰ - v⃗·σ⃗` of a four-vector `v`:
`V * V = 2 v⁰ V - ⟪v, v⟫ₘ • 1`. Here `v⁰` is the time component of `v`. The trace of `V` is
`2 v⁰`, and its determinant is the Minkowski square `⟪v, v⟫ₘ`. -/
lemma sum_pauliSelfAdjoint'_mul_self (v : Vector 3) :
    (∑ μ, v μ • (pauliSelfAdjoint' μ).1) * ∑ μ, v μ • (pauliSelfAdjoint' μ).1 =
      (2 * v.timeComponent) • ∑ μ, v μ • (pauliSelfAdjoint' μ).1 - ⟪v, v⟫ₘ • 1 := by
  rw [minkowskiProduct_toCoord, timeComponent_eq_apply_inl_zero,
    sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, vectorMatrix_sq,
    sq]
  module

/-- The determinant of the matrix `v⁰ - v⃗·σ⃗` of a four-vector `v` is its Minkowski square
`⟪v, v⟫ₘ`. -/
lemma det_sum_pauliSelfAdjoint' (v : Vector 3) :
    (∑ μ, v μ • (pauliSelfAdjoint' μ).1).det = (⟪v, v⟫ₘ : ℂ) := by
  have h := Matrix.mul_adjugate (∑ μ, v μ • (pauliSelfAdjoint' μ).1)
  rw [adjugate_sum_pauliSelfAdjoint', sum_pauliMatrix_eq_smul_one_add_vectorMatrix,
    sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix] at h
  simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    vectorMatrix_sq, sq] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    Complex.real_smul, mul_one, smul_eq_mul] at h00
  rw [sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix, ← h00, minkowskiProduct_toCoord]
  push_cast
  ring

/-- For a timelike four-vector `v`, the matrix `v⁰ - v⃗·σ⃗` divided by the square root of the
Minkowski square `⟪v, v⟫ₘ` has determinant one, so it lies in `SL(2, ℂ)`. -/
lemma det_inv_sqrt_smul_sum_pauliSelfAdjoint' {v : Vector 3} (hv : 0 < ⟪v, v⟫ₘ) :
    ((((√⟪v, v⟫ₘ : ℝ) : ℂ)⁻¹) • ∑ μ, v μ • (pauliSelfAdjoint' μ).1).det = 1 := by
  rw [Matrix.det_smul, det_sum_pauliSelfAdjoint', Fintype.card_fin, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt hv.le, inv_mul_cancel₀ (by exact_mod_cast hv.ne')]

end Vector

end Lorentz
