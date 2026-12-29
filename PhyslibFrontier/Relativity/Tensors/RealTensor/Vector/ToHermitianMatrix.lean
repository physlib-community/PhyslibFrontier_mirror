/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# The Hermitian matrix of a four-vector

## i. Overview

In 3+1 dimensions a four-vector `v` can be written as a two by two complex matrix. Contracting
its components `v μ` with the covariant Pauli matrices `pauliSelfAdjoint' μ` gives the matrix
`toHermitianMatrix v`, which is `v⁰ - v⃗·σ⃗`. Here `v⁰` is the time component of `v`. The group
`SL(2, ℂ)`, the double cover of the restricted Lorentz group, acts on these matrices by
`V ↦ A V Aᴴ`.

The matrix depends linearly on the four-vector, so `toHermitianMatrix` is a real-linear map. This
is the form needed to differentiate the matrix along a curve of four-vectors, for example along
`t ↦ exp(t X) v` for a Lorentz generator `X`.

In this module we record the basic algebra of this matrix. It is Hermitian, because the
components of a four-vector are real. Different four-vectors give different matrices. The
determinant of `V = toHermitianMatrix v` is the Minkowski square `⟪v, v⟫ₘ`, and its trace is
`2 v⁰`. So `V` obeys the Cayley–Hamilton identity `V * V = 2 v⁰ V - ⟪v, v⟫ₘ • 1`. For a timelike
four-vector, dividing `V` by `√⟪v, v⟫ₘ` gives a matrix of determinant one, an element of
`SL(2, ℂ)`.

The adjugate of `V` is `v⁰ + v⃗·σ⃗`, and `V` plus its adjugate is `2 v⁰` times the identity. For two
four-vectors `a` and `v`, polarizing the determinant gives
`V(a) adj(V(v)) + V(v) adj(V(a)) = 2 ⟪a, v⟫ₘ`. From this, `V(a) adj(V(v)) V(a)` is the matrix of
the four-vector `2 ⟪a, v⟫ₘ a - ⟪a, a⟫ₘ v`. Here `V(a)` stands for `toHermitianMatrix a` and
`adj` for the adjugate.

These facts give the boost from rest to a four-momentum as an explicit `SL(2, ℂ)` matrix,
`Lorentz.ISL2C.standardBoost`.

Parity reverses the spatial part `v⃗` of the four-vector. So it turns `v⁰ - v⃗·σ⃗` into
`v⁰ + v⃗·σ⃗`, which is the adjugate of the matrix of `v`.

## ii. Key results

- `Lorentz.Vector.toHermitianMatrix` : the matrix `v⁰ - v⃗·σ⃗` of a four-vector `v`, as a linear
  map.
- `Lorentz.Vector.toHermitianMatrix_eq_smul_one_sub_vectorMatrix` : the matrix of a four-vector
  written with Physlib's Pauli vector `vectorMatrix`.
- `Lorentz.Vector.toHermitianMatrix_eq_of` : the entries of the matrix of a four-vector.
- `Lorentz.Vector.adjugate_toHermitianMatrix` : the adjugate of `v⁰ - v⃗·σ⃗` is `v⁰ + v⃗·σ⃗`.
- `Lorentz.Vector.isHermitian_toHermitianMatrix` : the matrix of a four-vector is Hermitian.
- `Lorentz.Vector.toHermitianMatrix_injective` : a four-vector is determined by its matrix.
- `Lorentz.Vector.toHermitianMatrix_mul_self` : the Cayley–Hamilton identity for the matrix of
  a four-vector.
- `Lorentz.Vector.det_toHermitianMatrix` : the determinant of the matrix of a four-vector `v` is
  `⟪v, v⟫ₘ`.
- `Lorentz.Vector.toHermitianMatrix_add_adjugate` : the matrix of a four-vector `v` plus its
  adjugate is `2 v⁰` times the identity.
- `Lorentz.Vector.toHermitianMatrix_mul_adjugate_add_toHermitianMatrix_mul_adjugate` : the
  polarized determinant `V(a) adj(V(v)) + V(v) adj(V(a)) = 2 ⟪a, v⟫ₘ`.
- `Lorentz.Vector.toHermitianMatrix_mul_adjugate_mul_toHermitianMatrix` : `V(a) adj(V(v)) V(a)` is
  the matrix of `2 ⟪a, v⟫ₘ a - ⟪a, a⟫ₘ v`.
- `Lorentz.Vector.det_inv_sqrt_smul_toHermitianMatrix` : for a timelike four-vector `v`, its
  matrix divided by `√⟪v, v⟫ₘ` has determinant one.
- `Lorentz.Vector.toHermitianMatrix_parity_smul` : the matrix of the parity-reflected four-vector
  is `v⁰ + v⃗·σ⃗`.

## iii. Table of contents

- A. The matrix of a four-vector
- B. The matrix is Hermitian and determines the four-vector
- C. The square, the adjugate and the determinant of the matrix
- D. Parity

## iv. References

* Steane, An introduction to spinors, section III, equation (38), a four-vector written as a
  Hermitian matrix, whose determinant is its Minkowski square.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E38>. [ref: steane2013_spinors]
* Wikipedia contributors, Cayley–Hamilton theorem, section Examples, subsection 2 × 2 matrices
  (a `2 × 2` matrix `A` obeys `A² - tr(A) A + det(A) I = 0`, written there with the entries of
  `A`). <https://en.wikipedia.org/wiki/Cayley%E2%80%93Hamilton_theorem#2_%C3%97_2_matrices>.
  [ref: wikipedia_cayley_hamilton_theorem]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open PauliMatrix Matrix

/-!

## A. The matrix of a four-vector

-/

/-- The Hermitian matrix `v⁰ - v⃗·σ⃗` of a four-vector `v`, as a real-linear map. It contracts the
components `v μ` with the covariant Pauli matrices `pauliSelfAdjoint' μ`. -/
noncomputable def toHermitianMatrix : Vector 3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := ∑ μ, v μ • (pauliSelfAdjoint' μ).1
  map_add' v w := by
    simp only [apply_add, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [apply_smul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The matrix of a four-vector `v` is the sum of its components `v μ` times the covariant Pauli
matrices `pauliSelfAdjoint' μ`. -/
lemma toHermitianMatrix_apply (v : Vector 3) :
    toHermitianMatrix v = ∑ μ, v μ • (pauliSelfAdjoint' μ).1 := rfl

/-- The matrix of the basis four-vector of the direction `μ` is the covariant Pauli matrix
`pauliSelfAdjoint' μ`. So the time basis vector gives the identity, and the spatial basis vector of
the axis `i` gives minus the Pauli matrix `σ_i`. -/
lemma toHermitianMatrix_basis (μ : Fin 1 ⊕ Fin 3) :
    toHermitianMatrix (basis μ) = (pauliSelfAdjoint' μ).1 := by
  simp [toHermitianMatrix_apply, basis_apply]

/-- The matrix of a four-vector `v` is its time component `v (Sum.inl 0)` times the identity minus
Physlib's Pauli vector `vectorMatrix` of its spatial components `v (Sum.inr i)`. -/
lemma toHermitianMatrix_eq_smul_one_sub_vectorMatrix (v : Vector 3) :
    toHermitianMatrix v = v (Sum.inl 0) • 1 - vectorMatrix (fun i => v (Sum.inr i)) :=
  sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix _

/-- The matrix of a four-vector `v` written out entry by entry. Here `v⁰` is `v (Sum.inl 0)` and
`v_x`, `v_y`, `v_z` are `v (Sum.inr 0)`, `v (Sum.inr 1)`, `v (Sum.inr 2)`. The diagonal entries
are `v⁰ - v_z` and `v⁰ + v_z`, and the top-right entry is `-v_x + v_y I`. -/
lemma toHermitianMatrix_eq_of (v : Vector 3) :
    toHermitianMatrix v = !![(v (Sum.inl 0) - v (Sum.inr 2) : ℂ),
      -v (Sum.inr 0) + v (Sum.inr 1) * Complex.I; -v (Sum.inr 0) - v (Sum.inr 1) * Complex.I,
      v (Sum.inl 0) + v (Sum.inr 2)] := by
  rw [toHermitianMatrix_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pauliSelfAdjoint'_inl_val, pauliSelfAdjoint'_inr_val, pauliMatrix_inl_zero_eq_one,
    pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The adjugate of the matrix `v⁰ - v⃗·σ⃗` of a four-vector `v` is `∑ μ, v μ • σ μ`, which is
`v⁰ + v⃗·σ⃗`. -/
lemma adjugate_toHermitianMatrix (v : Vector 3) :
    (toHermitianMatrix v).adjugate = ∑ μ, v μ • σ μ :=
  adjugate_sum_pauliSelfAdjoint' _

/-!

## B. The matrix is Hermitian and determines the four-vector

-/

/-- The matrix of a four-vector `v` is Hermitian, because the components of `v` are real and the
covariant Pauli matrices are Hermitian. -/
lemma isHermitian_toHermitianMatrix (v : Vector 3) : (toHermitianMatrix v).IsHermitian :=
  isSelfAdjoint_sum _ fun μ _ => (IsSelfAdjoint.all (v μ)).smul (pauliSelfAdjoint' μ).2

/-- A four-vector is determined by its matrix, since the covariant Pauli matrices are linearly
independent. -/
lemma toHermitianMatrix_injective : Function.Injective toHermitianMatrix := by
  refine (injective_iff_map_eq_zero toHermitianMatrix).mpr fun v hv => ext_of_apply fun μ => ?_
  have hg : ∑ μ, v μ • pauliSelfAdjoint' μ = 0 :=
    Subtype.ext (by simpa [toHermitianMatrix_apply] using hv)
  exact Fintype.linearIndependent_iff.mp pauliSelfAdjoint'_linearly_independent _ hg μ

/-!

## C. The square, the adjugate and the determinant of the matrix

-/

/-- The matrix `V = toHermitianMatrix v` of a four-vector `v` obeys the Cayley–Hamilton identity
`V * V = 2 v⁰ V - ⟪v, v⟫ₘ • 1`, where `v⁰` is the time component of `v`. This is the
Cayley–Hamilton theorem for `2 × 2` matrices, with trace `2 v⁰` and determinant `⟪v, v⟫ₘ`. -/
lemma toHermitianMatrix_mul_self (v : Vector 3) :
    toHermitianMatrix v * toHermitianMatrix v =
      (2 * v.timeComponent) • toHermitianMatrix v - ⟪v, v⟫ₘ • 1 := by
  rw [toHermitianMatrix_eq_smul_one_sub_vectorMatrix, minkowskiProduct_toCoord,
    timeComponent_eq_apply_inl_zero]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, vectorMatrix_sq,
    sq]
  module

/-- The determinant of the matrix of a four-vector `v` is its Minkowski square `⟪v, v⟫ₘ`. -/
lemma det_toHermitianMatrix (v : Vector 3) : (toHermitianMatrix v).det = (⟪v, v⟫ₘ : ℂ) := by
  have h := Matrix.mul_adjugate (toHermitianMatrix v)
  rw [adjugate_toHermitianMatrix, sum_pauliMatrix_eq_smul_one_add_vectorMatrix,
    toHermitianMatrix_eq_smul_one_sub_vectorMatrix] at h
  simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    vectorMatrix_sq, sq] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    Complex.real_smul, mul_one, smul_eq_mul] at h00
  rw [toHermitianMatrix_eq_smul_one_sub_vectorMatrix, ← h00, minkowskiProduct_toCoord]
  push_cast
  ring

/-- The matrix `V = toHermitianMatrix v` of a four-vector `v` plus its adjugate is twice the time
component `v⁰` of `v` times the identity. -/
lemma toHermitianMatrix_add_adjugate (v : Vector 3) :
    toHermitianMatrix v + (toHermitianMatrix v).adjugate = (2 * v.timeComponent) • 1 := by
  rw [adjugate_toHermitianMatrix, sum_pauliMatrix_eq_smul_one_add_vectorMatrix,
    toHermitianMatrix_eq_smul_one_sub_vectorMatrix, timeComponent_eq_apply_inl_zero]
  module

/-- For two four-vectors `a` and `v`, the product of the matrix of `a` with the adjugate of the
matrix of `v`, plus the same with `a` and `v` swapped, is twice their Minkowski product `⟪a, v⟫ₘ`
times the identity. -/
lemma toHermitianMatrix_mul_adjugate_add_toHermitianMatrix_mul_adjugate (a v : Vector 3) :
    toHermitianMatrix a * (toHermitianMatrix v).adjugate +
      toHermitianMatrix v * (toHermitianMatrix a).adjugate = (2 * ⟪a, v⟫ₘ) • 1 := by
  rw [adjugate_toHermitianMatrix, adjugate_toHermitianMatrix,
    sum_pauliMatrix_eq_smul_one_add_vectorMatrix, sum_pauliMatrix_eq_smul_one_add_vectorMatrix,
    toHermitianMatrix_eq_smul_one_sub_vectorMatrix, toHermitianMatrix_eq_smul_one_sub_vectorMatrix,
    minkowskiProduct_toCoord]
  have h := vectorMatrix_anticommutator (fun i => a (Sum.inr i)) (fun i => v (Sum.inr i))
  have e : (a (Sum.inl 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - vectorMatrix fun i => a (Sum.inr i)) *
        (v (Sum.inl 0) • 1 + vectorMatrix fun i => v (Sum.inr i)) +
      (v (Sum.inl 0) • 1 - vectorMatrix fun i => v (Sum.inr i)) *
        (a (Sum.inl 0) • 1 + vectorMatrix fun i => a (Sum.inr i)) =
      (2 * a (Sum.inl 0) * v (Sum.inl 0)) • 1 -
        ((vectorMatrix fun i => a (Sum.inr i)) * (vectorMatrix fun i => v (Sum.inr i)) +
          (vectorMatrix fun i => v (Sum.inr i)) * (vectorMatrix fun i => a (Sum.inr i))) := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [e, h, Complex.coe_smul, dotProduct]
  module

/-- For two four-vectors `a` and `v`, the matrix of `a` times the adjugate of the matrix of `v`
times the matrix of `a` is the matrix of the four-vector `2 ⟪a, v⟫ₘ a - ⟪a, a⟫ₘ v`. -/
lemma toHermitianMatrix_mul_adjugate_mul_toHermitianMatrix (a v : Vector 3) :
    toHermitianMatrix a * (toHermitianMatrix v).adjugate * toHermitianMatrix a =
      toHermitianMatrix ((2 * ⟪a, v⟫ₘ) • a - ⟪a, a⟫ₘ • v) := by
  rw [eq_sub_iff_add_eq.mpr
      (toHermitianMatrix_mul_adjugate_add_toHermitianMatrix_mul_adjugate a v), sub_mul,
    mul_assoc (toHermitianMatrix v), adjugate_mul, det_toHermitianMatrix, Complex.coe_smul,
    mul_smul_comm, mul_one, smul_mul_assoc, one_mul, map_sub, map_smul, map_smul]

/-- For a timelike four-vector `v`, the matrix of `v` divided by the square root of the Minkowski
square `⟪v, v⟫ₘ` has determinant one, so it lies in `SL(2, ℂ)`. -/
lemma det_inv_sqrt_smul_toHermitianMatrix {v : Vector 3} (hv : 0 < ⟪v, v⟫ₘ) :
    ((((√⟪v, v⟫ₘ : ℝ) : ℂ)⁻¹) • toHermitianMatrix v).det = 1 := by
  rw [Matrix.det_smul, det_toHermitianMatrix, Fintype.card_fin, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt hv.le, inv_mul_cancel₀ (by exact_mod_cast hv.ne')]

/-!

## D. Parity

-/

/-- The matrix of the parity-reflected four-vector is `∑ μ, v μ • σ μ`, which is `v⁰ + v⃗·σ⃗`. Here
`v` is the four-vector and `σ μ` are the Pauli matrices. -/
lemma toHermitianMatrix_parity_smul (v : Vector 3) :
    toHermitianMatrix ((LorentzGroup.parity : LorentzGroup 3) • v) = ∑ μ, v μ • σ μ := by
  rw [toHermitianMatrix_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LorentzGroup.parity_smul_apply]
  rcases μ with μ | i
  · fin_cases μ
    simp [minkowskiMatrix.inl_0_inl_0, pauliSelfAdjoint'_inl_val]
  · simp [minkowskiMatrix.inr_i_inr_i, pauliSelfAdjoint'_inr_val]

end Vector

end Lorentz
