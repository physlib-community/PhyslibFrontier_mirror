/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
/-!

# Orthogonal matrices mapped by a ring homomorphism

## i. Overview

Let `A` be an orthogonal matrix over a commutative ring, so that `Aᵀ * A = 1`. Mapping its entries
by a ring homomorphism `f` gives a matrix with the same property. If moreover `A` has
determinant one, so has the mapped matrix. For example, a real rotation matrix read as a complex
matrix is still orthogonal with determinant one. We state these as equations rather than as
membership in `Matrix.orthogonalGroup`, since over a ring with a nontrivial star, such as `ℂ`,
Mathlib's unitary and orthogonal groups use different stars.

## ii. Key results

- `Matrix.transpose_map_mul_map_of_mem_orthogonalGroup` : `(A.map f)ᵀ * A.map f = 1` for an
  orthogonal matrix `A`.
- `Matrix.det_map_of_mem_specialOrthogonalGroup` : `(A.map f).det = 1` for a special orthogonal
  matrix `A`.

## iii. Table of contents

- A. Orthogonal matrices mapped by a ring homomorphism

## iv. References

* Wikipedia contributors, Orthogonal matrix, introduction (a square matrix is orthogonal when its
  transpose is its inverse). <https://en.wikipedia.org/wiki/Orthogonal_matrix>.
  [ref: wikipedia_orthogonal_matrix]

-/

@[expose] public section

namespace Matrix

/-!

## A. Orthogonal matrices mapped by a ring homomorphism

-/

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- Mapping the entries of an orthogonal matrix `A` by a ring homomorphism `f` gives a matrix
whose transpose is its inverse. -/
lemma transpose_map_mul_map_of_mem_orthogonalGroup {A : Matrix n n R}
    (hA : A ∈ orthogonalGroup n R) (f : R →+* S) : (A.map f)ᵀ * A.map f = 1 := by
  rw [← transpose_map, ← Matrix.map_mul, (mem_orthogonalGroup_iff' _ _).mp hA,
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- Mapping the entries of a special orthogonal matrix `A` by a ring homomorphism `f` gives a
matrix of determinant one. -/
lemma det_map_of_mem_specialOrthogonalGroup {A : Matrix n n R}
    (hA : A ∈ specialOrthogonalGroup n R) (f : R →+* S) : (A.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, (mem_specialOrthogonalGroup_iff.mp hA).2,
    map_one]

end Matrix
