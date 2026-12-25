/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# The Lie algebra `sp(2n)` in the hermitian presentation

## i. Overview

The compact symplectic group `Sp(n)`, also written `USp(2n)`, is the group of unitary
`2n × 2n` matrices that preserve the antisymmetric form `J`. In block form `J` has rows
`(0, -1)` and `(1, 0)`. Physicists call the Lie algebra of this group `sp(2n)`, so that `sp(2)`
is `su(2)` and `sp(4)` is `so(5)`.

As for `su(n)` in `SULieAlgebra`, the generators are taken hermitian, with a generator `X`
giving the group elements `exp(i θ X)`. The Lie algebra `sp(2n)` is then the hermitian
`2n × 2n` matrices `X` with `Xᵀ J = -J X`, with the bracket `⁅X, Y⁆ = i (X Y - Y X)`. Such
matrices are traceless, so `sp(2n)` is a subalgebra of `su(2n)`. It is defined here as that
subalgebra.

Multiplying a generator by `i` gives a skew-hermitian matrix in the complex symplectic Lie
algebra, Mathlib's `LieAlgebra.Symplectic.sp`. So `sp(2n)` is the compact real form of that
algebra.

## ii. Key results

- `SpLieAlgebra.symplecticMatrix` : the matrix `J` of the antisymmetric form.
- `SpLieAlgebra n` : the Lie algebra `sp(2n)`, as a real Lie algebra.
- `SpLieAlgebra.transpose_val_mul_symplecticMatrix` : a generator `X` obeys `Xᵀ J = -J X`.
- `SpLieAlgebra.mem_lieSubalgebra_iff_mem_sp` : a generator of `su(2n)` is in `sp(2n)` exactly
  when `i` times it is in Mathlib's complex symplectic Lie algebra.

## iii. Table of contents

- A. The antisymmetric form
- B. The Lie algebra
- C. Relation to the complex symplectic Lie algebra

## iv. References

* H. Georgi, Lie Algebras in Particle Physics, 2nd ed., chapter 26, where the algebras `Sp(2n)`
  are described. [ref: georgi_lie_algebras]

-/

@[expose] public section

open Matrix

namespace SpLieAlgebra

variable {n : ℕ}

/-!

## A. The antisymmetric form

-/

/-- The matrix `J` of the antisymmetric form preserved by the compact symplectic group. In
  blocks of size `n` its rows are `(0, -1)` and `(1, 0)`. It is Mathlib's `Matrix.J`, with rows
  and columns numbered from `0` to `2n - 1`. -/
def symplecticMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (J (Fin n) ℂ)

/-- The matrix `J` of the antisymmetric form is antisymmetric. -/
@[simp]
lemma transpose_symplecticMatrix : (symplecticMatrix n)ᵀ = -symplecticMatrix n := by
  rw [symplecticMatrix, transpose_reindex, J_transpose]
  rfl

/-- The matrix `J` of the antisymmetric form squares to `-1`. -/
@[simp]
lemma symplecticMatrix_mul_self : symplecticMatrix n * symplecticMatrix n = -1 := by
  rw [symplecticMatrix, ← coe_reindexAlgEquiv ℂ ℂ, ← map_mul, J_squared, map_neg, map_one]

/-- The matrix `J` of the antisymmetric form is invertible, with inverse `-J`. -/
lemma isUnit_symplecticMatrix : IsUnit (symplecticMatrix n) :=
  IsUnit.of_mul_eq_one (-symplecticMatrix n) (by rw [mul_neg, symplecticMatrix_mul_self, neg_neg])

/-!

## B. The Lie algebra

If `Xᵀ J = -J X` and `Yᵀ J = -J Y`, then `(X Y - Y X)ᵀ J = -J (X Y - Y X)`. So the generators
obeying this condition are closed under the bracket of `su(2n)`.

-/

/-- The Lie algebra `sp(2n)` as a subalgebra of `su(2n)`. It consists of the generators `X` of
  `su(2n)` with `Xᵀ J = -J X`, where `J` is the matrix of the antisymmetric form. -/
def lieSubalgebra (n : ℕ) : LieSubalgebra ℝ (SULieAlgebra (n + n) ℂ) where
  carrier := {X | X.1ᵀ * symplecticMatrix n = -(symplecticMatrix n * X.1)}
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Submodule.coe_add, transpose_add, add_mul, hX, hY, mul_add, neg_add]
  zero_mem' := by simp
  smul_mem' r X hX := by
    rw [Set.mem_ofPred_eq] at hX ⊢
    rw [Submodule.coe_smul, transpose_smul, smul_mul_assoc, hX, mul_smul_comm, smul_neg]
  lie_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq] at hX hY ⊢
    rw [SULieAlgebra.val_bracket, transpose_smul, transpose_sub, transpose_mul, transpose_mul,
      smul_mul_assoc, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hX, hY, mul_neg, mul_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, hY, mul_smul_comm, mul_sub, neg_mul, neg_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    module

/-- The Lie algebra `sp(2n)` of the compact symplectic group, in the hermitian presentation. Its
  elements are the hermitian `2n × 2n` matrices `X` with `Xᵀ J = -J X`, where `J` is the matrix
  of the antisymmetric form. It is a real Lie algebra with the bracket `⁅X, Y⁆ = i (X Y - Y X)`.
  For example, `SpLieAlgebra 2` is `sp(4)`. -/
abbrev _root_.SpLieAlgebra (n : ℕ) : Type := ↥(lieSubalgebra n)

/-- A generator `X` of `su(2n)` is in `sp(2n)` exactly when `Xᵀ J = -J X`, where `J` is the
  matrix of the antisymmetric form. -/
lemma mem_lieSubalgebra_iff (X : SULieAlgebra (n + n) ℂ) :
    X ∈ lieSubalgebra n ↔ X.1ᵀ * symplecticMatrix n = -(symplecticMatrix n * X.1) := Iff.rfl

/-- The matrix `X` of a generator of `sp(2n)` obeys `Xᵀ J = -J X`, where `J` is the matrix of the
  antisymmetric form. -/
lemma transpose_val_mul_symplecticMatrix (X : SpLieAlgebra n) :
    X.1.1ᵀ * symplecticMatrix n = -(symplecticMatrix n * X.1.1) := X.2

/-!

## C. Relation to the complex symplectic Lie algebra

-/

/-- A generator `X` of `su(2n)` is in `sp(2n)` exactly when the skew-hermitian matrix `i X` is in
  the complex symplectic Lie algebra, Mathlib's `LieAlgebra.Symplectic.sp`. -/
lemma mem_lieSubalgebra_iff_mem_sp (X : SULieAlgebra (n + n) ℂ) :
    X ∈ lieSubalgebra n ↔ reindex finSumFinEquiv.symm finSumFinEquiv.symm (Complex.I • X.1) ∈
      LieAlgebra.Symplectic.sp (Fin n) ℂ := by
  rw [mem_lieSubalgebra_iff, LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    ← (reindex (finSumFinEquiv (m := n) (n := n)) finSumFinEquiv).injective.eq_iff]
  simp only [reindex_apply, Equiv.symm_symm, transpose_submatrix, transpose_smul, submatrix_smul,
    Pi.smul_apply, ← submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, submatrix_submatrix,
    Equiv.self_comp_symm, submatrix_id_id, submatrix_neg, Pi.neg_apply, smul_mul_assoc,
    mul_neg, mul_smul_comm, ← smul_neg]
  exact (smul_right_injective _ Complex.I_ne_zero).eq_iff.symm

end SpLieAlgebra
