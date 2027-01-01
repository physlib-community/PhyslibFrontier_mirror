/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The change of basis from the eigenbasis of a Hermitian matrix

## i. Overview

A Hermitian matrix `H` is diagonalized by a unitary matrix `U` whose columns are an orthonormal
eigenbasis. Mathlib's spectral theorem writes `H` as `U D U†`, with `D` the diagonal matrix of the
eigenvalues. Conjugation `A ↦ U A U†` is a ⋆-automorphism of the matrix algebra. It takes a matrix
written in the eigenbasis to the same matrix written in the original basis. In particular it takes
`D` to `H`.

## ii. Key results

- `Matrix.IsHermitian.eigenbasisStarAlgEquiv` : the ⋆-automorphism `A ↦ U A U†` of the matrix
  algebra.
- `Matrix.IsHermitian.eigenbasisStarAlgEquiv_apply` : its value `U A U†`.
- `Matrix.IsHermitian.eigenbasisStarAlgEquiv_symm_apply` : the value `U† A U` of its inverse.

## iii. Table of contents

- A. The ⋆-automorphism

## iv. References

* Wikipedia contributors, Spectral theorem, section "Hermitian maps and Hermitian matrices"
  (diagonalization of a Hermitian matrix by a unitary matrix).
  <https://en.wikipedia.org/wiki/Spectral_theorem#Hermitian_maps_and_Hermitian_matrices>.
  [ref: wikipedia_spectral_theorem]

-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι 𝕜}
  (hH : H.IsHermitian)

/-! ## A. The ⋆-automorphism -/

/-- The ⋆-automorphism `A ↦ U A U†` of the matrix algebra, where `U` is the unitary matrix whose
columns are the eigenvectors of the Hermitian matrix. It takes a matrix written in the eigenbasis
to the same matrix written in the original basis. -/
def eigenbasisStarAlgEquiv : Matrix ι ι 𝕜 ≃⋆ₐ[𝕜] Matrix ι ι 𝕜 :=
  Unitary.conjStarAlgAut 𝕜 _ hH.eigenvectorUnitary

/-- The change of basis from the eigenbasis of a Hermitian matrix takes a matrix `A` to `U A U†`,
where `U` is the unitary matrix whose columns are the eigenvectors of the Hermitian matrix. -/
lemma eigenbasisStarAlgEquiv_apply (A : Matrix ι ι 𝕜) :
    hH.eigenbasisStarAlgEquiv A = (hH.eigenvectorUnitary : Matrix ι ι 𝕜) * A *
      star (hH.eigenvectorUnitary : Matrix ι ι 𝕜) := rfl

/-- The inverse of the change of basis from the eigenbasis of a Hermitian matrix takes a matrix `A`
to `U† A U`, where `U` is the unitary matrix whose columns are the eigenvectors of the Hermitian
matrix. -/
lemma eigenbasisStarAlgEquiv_symm_apply (A : Matrix ι ι 𝕜) :
    hH.eigenbasisStarAlgEquiv.symm A = star (hH.eigenvectorUnitary : Matrix ι ι 𝕜) * A *
      (hH.eigenvectorUnitary : Matrix ι ι 𝕜) := rfl

end Matrix.IsHermitian
