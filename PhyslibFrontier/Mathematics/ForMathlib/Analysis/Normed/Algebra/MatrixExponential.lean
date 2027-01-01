/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix
/-!

# Exponentials of matrices

## i. Overview

Mathlib computes the exponential of a block diagonal matrix built from a family of blocks with
`Matrix.blockDiagonal` (`Matrix.exp_blockDiagonal`). Here we do the same for a matrix built from
two blocks with `Matrix.fromBlocks`. The exponential of `fromBlocks A 0 0 D`, with square blocks
`A` and `D` on the diagonal, is the matrix with blocks `exp A` and `exp D`.

As in Mathlib's `Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`, the entries lie in a
complete normed algebra over `ℚ`. The proof uses the operator norm on matrices, opened as a scoped
instance, but the statement needs no norm on matrices.

We also show that the exponential of a Hermitian complex matrix is positive definite.

## ii. Key results

- `Matrix.exp_fromBlocks_zero_zero` : the exponential of a block diagonal matrix is block
  diagonal, with the exponentials of the blocks.
- `Matrix.IsHermitian.exp_posDef` : the exponential of a Hermitian matrix is positive definite.

## iii. Table of contents

- A. Block diagonal matrices
- B. Hermitian matrices

## iv. References

* Wikipedia contributors, Matrix exponential, section Using the Jordan canonical form (the
  exponential of a direct sum of blocks is the direct sum of their exponentials).
  <https://en.wikipedia.org/wiki/Matrix_exponential#Using_the_Jordan_canonical_form>.
  [ref: wikipedia_matrix_exponential]
* Wikipedia contributors, Matrix exponential, section "Properties" (the exponential of a Hermitian
  matrix is positive definite).
  <https://en.wikipedia.org/wiki/Matrix_exponential#Properties>.
  [ref: wikipedia_matrix_exponential]

-/

@[expose] public section

open NormedSpace

namespace Matrix

/-!

## A. Block diagonal matrices

-/

section BlockDiagonal

variable {m n 𝔸 : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

open scoped Norms.Operator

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

end BlockDiagonal

/-!

## B. Hermitian matrices

-/

namespace IsHermitian

open scoped Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The exponential of a Hermitian complex matrix is positive definite. -/
lemma exp_posDef (hH : H.IsHermitian) : (NormedSpace.exp H).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp
    (IsSelfAdjoint.exp_nonneg hH.isSelfAdjoint)).posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

end IsHermitian

end Matrix
