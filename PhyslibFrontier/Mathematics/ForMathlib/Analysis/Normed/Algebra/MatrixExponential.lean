/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix
/-!

# Exponentials of reindexed and block diagonal matrices

## i. Overview

Mathlib computes the exponential of a block diagonal matrix built with `Matrix.blockDiagonal`
(`Matrix.exp_blockDiagonal`). Here we give two related facts. Relabelling the rows and columns
of a square matrix by the same bijection commutes with the exponential. The exponential of a
matrix `fromBlocks A 0 0 D`, with square blocks `A` and `D` on the diagonal, is the matrix with
blocks `exp A` and `exp D`.

As in Mathlib's `Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`, the entries lie in a
complete normed algebra over `ℚ`. The proofs use the operator norm on matrices, opened as a scoped
instance, but the statements need no norm on matrices.

## ii. Key results

- `Matrix.exp_submatrix_equiv_self` : the exponential commutes with relabelling rows and columns.
- `Matrix.exp_fromBlocks_zero_zero` : the exponential of a block diagonal matrix is block
  diagonal, with the exponentials of the blocks.

## iii. Table of contents

- A. Reindexed and block diagonal matrices

## iv. References

* Wikipedia contributors, Matrix exponential, section Elementary properties (the exponential of
  a conjugate `Y X Y⁻¹`; relabelling rows and columns is conjugation by a permutation matrix).
  <https://en.wikipedia.org/wiki/Matrix_exponential#Elementary_properties>.
  [ref: wikipedia_matrix_exponential]
* Wikipedia contributors, Matrix exponential, section Using the Jordan canonical form (the
  exponential of a direct sum of blocks is the direct sum of their exponentials).
  <https://en.wikipedia.org/wiki/Matrix_exponential#Using_the_Jordan_canonical_form>.
  [ref: wikipedia_matrix_exponential]

-/

@[expose] public section

open NormedSpace

namespace Matrix

variable {m n 𝔸 : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

open scoped Norms.Operator

/-!

## A. Reindexed and block diagonal matrices

-/

set_option backward.isDefEq.respectTransparency false in
/-- Relabelling the rows and columns of a square matrix by the same bijection `e` commutes with
the exponential. -/
lemma exp_submatrix_equiv_self (e : n ≃ m) (A : Matrix m m 𝔸) :
    exp (A.submatrix e e) = (exp A).submatrix e e :=
  (map_exp (reindexAlgEquiv ℚ 𝔸 e.symm) (continuous_id.matrix_reindex e.symm e.symm) A).symm

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of the block diagonal matrix with square blocks `A` and `D` is the block
diagonal matrix with blocks `exp A` and `exp D`. -/
lemma exp_fromBlocks_zero_zero (A : Matrix m m 𝔸) (D : Matrix n n 𝔸) :
    exp (fromBlocks A 0 0 D) = fromBlocks (exp A) 0 0 (exp D) := by
  let g : Matrix m m 𝔸 × Matrix n n 𝔸 →+* Matrix (m ⊕ n) (m ⊕ n) 𝔸 :=
    { toFun x := fromBlocks x.1 0 0 x.2
      map_one' := fromBlocks_one
      map_mul' x y := by simp [fromBlocks_multiply]
      map_zero' := fromBlocks_zero
      map_add' x y := by simp [fromBlocks_add] }
  have h := map_exp g (continuous_fst.matrix_fromBlocks continuous_const continuous_const
    continuous_snd) (A, D)
  rw [← Prod.fst_exp (A, D), ← Prod.snd_exp (A, D)]
  exact h.symm

end Matrix
