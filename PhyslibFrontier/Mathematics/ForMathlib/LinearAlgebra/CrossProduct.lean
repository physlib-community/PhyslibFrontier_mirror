/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
/-!

# The cross product of transformed vectors

## i. Overview

Let `M` be a `3 × 3` matrix over a commutative ring. The cross product of the vectors `M *ᵥ a`
and `M *ᵥ b` is the transpose of the adjugate of `M` applied to the cross product of `a` and `b`.
The transposed adjugate is the cofactor matrix of `M`. When the transpose of `M` is its inverse
and its determinant is one, the adjugate of `M` is its transpose. So such a matrix commutes with
the cross product: `M *ᵥ (a ⨯₃ b) = (M *ᵥ a) ⨯₃ (M *ᵥ b)`. Over the real numbers these matrices
form the special orthogonal group.

## ii. Key results

- `Matrix.mulVec_cross_mulVec` : `(M *ᵥ a) ⨯₃ (M *ᵥ b) = (adjugate M)ᵀ *ᵥ (a ⨯₃ b)`.
- `Matrix.mulVec_cross_of_transpose_mul_self_eq_one` : if `Mᵀ * M = 1` and `M.det = 1`, then
  `M *ᵥ (a ⨯₃ b) = (M *ᵥ a) ⨯₃ (M *ᵥ b)`.

## iii. Table of contents

- A. The cross product of transformed vectors

## iv. References

* Wikipedia contributors, Cross product, section Algebraic properties (the cross product of
  vectors transformed by a matrix `M` is the cofactor matrix of `M` applied to their cross
  product, and rotations commute with the cross product).
  <https://en.wikipedia.org/wiki/Cross_product#Algebraic_properties>.
  [ref: wikipedia_cross_product]

-/

@[expose] public section

namespace Matrix

/-!

## A. The cross product of transformed vectors

-/

variable {R : Type*} [CommRing R]

/-- The cross product of two vectors transformed by a `3 × 3` matrix `M` is the transpose of the
adjugate of `M` applied to the cross product of the original vectors. -/
lemma mulVec_cross_mulVec (M : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R) :
    (M *ᵥ a) ⨯₃ (M *ᵥ b) = (adjugate M)ᵀ *ᵥ (a ⨯₃ b) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- A `3 × 3` matrix `M` whose transpose is its inverse and whose determinant is one commutes with
the cross product. -/
lemma mulVec_cross_of_transpose_mul_self_eq_one {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * M = 1) (hdet : M.det = 1) (a b : Fin 3 → R) :
    M *ᵥ (a ⨯₃ b) = (M *ᵥ a) ⨯₃ (M *ᵥ b) := by
  have h : adjugate M = Mᵀ := by
    calc adjugate M = adjugate M * (M * Mᵀ) := by rw [mul_eq_one_comm.mp hM, Matrix.mul_one]
      _ = Mᵀ := by rw [← Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.one_mul]
  rw [mulVec_cross_mulVec, h, transpose_transpose]

end Matrix
