/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
/-!

# The spherical basis matrix

## i. Overview

Let `e₀`, `e₁` and `e₂` be the standard basis vectors of `ℂ³`, and `I` the imaginary unit.
The spherical basis of `ℂ³` is `-(e₀ + I e₁) / √2`, `e₂` and `(e₀ - I e₁) / √2`. It is
orthonormal. Its vectors are eigenvectors of the rotation by the angle `θ` about the third axis,
with eigenvalues `exp(-I θ)`, `1` and `exp(I θ)`. The components of a vector `w` in this basis
are `-(w 0 - I w 1) / √2`, `w 2` and `(w 0 + I w 1) / √2`.

The matrix `Matrix.sphericalBasisMatrix` sends the standard components of a vector to its
spherical components. Its rows are the complex conjugates of the spherical basis vectors, so it
is unitary. Its conjugate transpose sends the spherical components back to the standard ones. We
also give the spherical components of the vectors `![1, I, 0]` and `![1, -I, 0]`.

## ii. Key results

- `Matrix.sphericalBasisMatrix` : the matrix sending standard to spherical components.
- `Matrix.sphericalBasisMatrix_mulVec` : the spherical components of a vector.
- `Matrix.sphericalBasisMatrix_mem_unitaryGroup` : the matrix is unitary.
- `Matrix.conjTranspose_sphericalBasisMatrix_mulVec` : the standard components of the vector
  with given spherical components.
- `Matrix.sphericalBasisMatrix_mulVec_conjTranspose_mulVec` : the conjugate transpose undoes the
  change to spherical components.
- `Matrix.sphericalBasisMatrix_mulVec_one_I_zero` and
  `Matrix.sphericalBasisMatrix_mulVec_one_neg_I_zero` : the vectors `![1, I, 0]` and
  `![1, -I, 0]` each have a single spherical component.

## iii. Table of contents

- A. The spherical basis matrix
- B. The vectors `![1, I, 0]` and `![1, -I, 0]`

## iv. References

* Wikipedia, Spherical basis, section "Basis definition", the spherical basis vectors and the
  spherical components of a vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

namespace Matrix

open Complex

/-!

## A. The spherical basis matrix

-/

/-- The matrix sending the standard components of a vector of `ℂ³` to its components in the
spherical basis `-(e₀ + I e₁) / √2`, `e₂` and `(e₀ - I e₁) / √2`. Here `e₀`, `e₁` and `e₂` are
the standard basis vectors of `ℂ³`, and `I` is the imaginary unit. -/
def sphericalBasisMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-((√2 : ℝ) : ℂ)⁻¹, I * ((√2 : ℝ) : ℂ)⁻¹, 0; 0, 0, 1;
    ((√2 : ℝ) : ℂ)⁻¹, I * ((√2 : ℝ) : ℂ)⁻¹, 0]

/-- The spherical components of the vector `w` are `-(w 0 - I w 1) / √2`, `w 2` and
`(w 0 + I w 1) / √2`, with `I` the imaginary unit. -/
lemma sphericalBasisMatrix_mulVec (w : Fin 3 → ℂ) :
    sphericalBasisMatrix *ᵥ w = ![-(w 0 - I * w 1) / ((√2 : ℝ) : ℂ), w 2,
      (w 0 + I * w 1) / ((√2 : ℝ) : ℂ)] := by
  ext j
  fin_cases j <;> simp [sphericalBasisMatrix, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The spherical basis matrix is unitary, since the spherical basis is orthonormal. -/
lemma sphericalBasisMatrix_mem_unitaryGroup :
    sphericalBasisMatrix ∈ unitaryGroup (Fin 3) ℂ := by
  have h : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat, one_div]
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphericalBasisMatrix, vecMul, dotProduct, Fin.sum_univ_three, star_apply]
  all_goals simp only [mul_mul_mul_comm I _ I, I_mul_I, h]
  all_goals norm_num

/-- The vector with spherical components `v 0`, `v 1` and `v 2` has the standard components
`(v 2 - v 0) / √2`, `-I (v 0 + v 2) / √2` and `v 1`, with `I` the imaginary unit. -/
lemma conjTranspose_sphericalBasisMatrix_mulVec (v : Fin 3 → ℂ) :
    sphericalBasisMatrixᴴ *ᵥ v = ![(v 2 - v 0) / ((√2 : ℝ) : ℂ),
      -(I * (v 0 + v 2)) / ((√2 : ℝ) : ℂ), v 1] := by
  ext j
  fin_cases j <;> simp [sphericalBasisMatrix, mulVec, dotProduct, Fin.sum_univ_three,
    conjTranspose_apply] <;> ring

/-- Applying the conjugate transpose of the spherical basis matrix and then the matrix itself
gives back the spherical components `v`. -/
lemma sphericalBasisMatrix_mulVec_conjTranspose_mulVec (v : Fin 3 → ℂ) :
    sphericalBasisMatrix *ᵥ (sphericalBasisMatrixᴴ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.mp sphericalBasisMatrix_mem_unitaryGroup, one_mulVec]

/-!

## B. The vectors `![1, I, 0]` and `![1, -I, 0]`

-/

/-- The vector `![1, I, 0]` has the spherical components `-√2`, `0` and `0`, where `I` is the
imaginary unit. -/
lemma sphericalBasisMatrix_mulVec_one_I_zero :
    sphericalBasisMatrix *ᵥ ![1, I, 0] = ![-((√2 : ℝ) : ℂ), 0, 0] := by
  rw [sphericalBasisMatrix_mulVec]
  ext j
  fin_cases j <;> simp
  field_simp
  norm_num [← ofReal_pow]

/-- The vector `![1, -I, 0]` has the spherical components `0`, `0` and `√2`, where `I` is the
imaginary unit. -/
lemma sphericalBasisMatrix_mulVec_one_neg_I_zero :
    sphericalBasisMatrix *ᵥ ![1, -I, 0] = ![0, 0, ((√2 : ℝ) : ℂ)] := by
  rw [sphericalBasisMatrix_mulVec]
  ext j
  fin_cases j <;> simp
  field_simp
  norm_num [← ofReal_pow]

end Matrix
