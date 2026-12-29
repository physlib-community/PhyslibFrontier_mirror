/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Physlib.Mathematics.Modules.CrossProductMatrix
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.CrossProduct
/-!

# Powers of the cross product matrix

## i. Overview

Physlib's `Matrix.crossProductMatrix ω` is the `3 × 3` matrix `[ω]ₓ` with `[ω]ₓ *ᵥ v = ω ⨯₃ v`.
In this module we compute its square and its cube. The square is the vector triple product
`ω ⨯₃ (ω ⨯₃ v) = (ω ⬝ᵥ v) ω - (ω ⬝ᵥ ω) v` written as a matrix. It is the outer product
`Matrix.vecMulVec ω ω` minus `ω ⬝ᵥ ω` times the identity. The cube is `-(ω ⬝ᵥ ω)` times the
matrix itself, since `[ω]ₓ` sends `ω` to zero. For a unit vector `ω` the cube is therefore
`-[ω]ₓ`, which sums the exponential series of `θ [ω]ₓ` into Rodrigues' formula. We also show
that `[ω]ₓ` acts as the cross product on vectors with entries in another commutative ring, such as
complex vectors. Finally, a rotation matrix `R` conjugates `[ω]ₓ` into the cross product matrix of
the rotated vector `R *ᵥ ω`, since rotations commute with the cross product.

## ii. Key results

- `Matrix.crossProductMatrix_mul_self` : the square of `[ω]ₓ` is `vecMulVec ω ω - (ω ⬝ᵥ ω) • 1`.
- `Matrix.crossProductMatrix_pow_three` : the cube of `[ω]ₓ` is `-(ω ⬝ᵥ ω) • [ω]ₓ`.
- `Matrix.crossProductMatrix_map_mulVec` : mapped into another commutative ring, `[ω]ₓ` still acts
  as the cross product with `ω`.
- `Matrix.mul_crossProductMatrix_mul_transpose` : for a rotation matrix `R`,
  `R * [ω]ₓ * Rᵀ = [R *ᵥ ω]ₓ`.

## iii. Table of contents

- A. The square and the cube of the cross product matrix
- B. The cross product with vectors over another ring
- C. Conjugation by rotation matrices

## iv. References

* Wikipedia contributors, Cross product, section Conversion to matrix multiplication (the
  skew-symmetric matrix `[ω]ₓ` of the cross product, and `[ω]ₓ ω = 0`).
  <https://en.wikipedia.org/wiki/Cross_product#Conversion_to_matrix_multiplication>.
  [ref: wikipedia_cross_product]
* Wikipedia contributors, Triple product, section Vector triple product (the expansion
  `a × (b × c) = (a · c) b - (a · b) c`, which gives the square of `[ω]ₓ`).
  <https://en.wikipedia.org/wiki/Triple_product#Vector_triple_product>.
  [ref: wikipedia_triple_product]
* Wikipedia contributors, Cross product, section Algebraic properties (rotation matrices commute
  with the cross product, `(R a) × (R b) = R (a × b)`).
  <https://en.wikipedia.org/wiki/Cross_product#Algebraic_properties>.
  [ref: wikipedia_cross_product]

-/

@[expose] public section

namespace Matrix

/-!

## A. The square and the cube of the cross product matrix

-/

/-- The square of the cross product matrix of `ω` is the outer product of `ω` with itself minus
`ω ⬝ᵥ ω` times the identity. -/
lemma crossProductMatrix_mul_self (ω : Fin 3 → ℝ) :
    crossProductMatrix ω * crossProductMatrix ω = vecMulVec ω ω - (ω ⬝ᵥ ω) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossProductMatrix, vecMulVec_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The cube of the cross product matrix of `ω` is `-(ω ⬝ᵥ ω)` times the matrix itself. -/
lemma crossProductMatrix_pow_three (ω : Fin 3 → ℝ) :
    crossProductMatrix ω ^ 3 = -(ω ⬝ᵥ ω) • crossProductMatrix ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, crossProductMatrix, dotProduct, Fin.sum_univ_three] <;> ring

/-!

## B. The cross product with vectors over another ring

-/

/-- Mapped into a commutative ring `R` by a ring homomorphism `f`, the cross product matrix of `ω`
still acts as the cross product, now with the image of `ω` in `R³`. -/
lemma crossProductMatrix_map_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R) (ω : Fin 3 → ℝ)
    (v : Fin 3 → R) : (crossProductMatrix ω).map f *ᵥ v = (fun i => f (ω i)) ⨯₃ v := by
  funext i
  fin_cases i <;>
    simp [crossProductMatrix, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-!

## C. Conjugation by rotation matrices

-/

/-- Conjugating the cross product matrix of `ω` by a rotation matrix `R` gives the cross product
matrix of the rotated vector `R *ᵥ ω`. -/
lemma mul_crossProductMatrix_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    R * crossProductMatrix ω * Rᵀ = crossProductMatrix (R *ᵥ ω) := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, crossProductMatrix_mulVec, crossProductMatrix_mulVec,
    mulVec_cross_of_transpose_mul_self_eq_one ((mem_orthogonalGroup_iff' _ _).mp hR.1) hR.2,
    mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hR.1, one_mulVec]

end Matrix
