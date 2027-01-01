/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
/-!

# Extending a square matrix by zero

## i. Overview

An injective map `e : m ↪ n` places the indices of an `m × m` matrix `M` among a larger set of
indices `n`. The extension of `M` by zero along `e` is the `n × n` matrix with the entry `M a b`
between `e a` and `e b`, and zeros elsewhere. It is `P M Pᵀ`, where the `n × m` matrix `P` is made
of the columns of the identity matrix picked out by `e`.

Extension by zero respects sums, differences, scalar multiples, products and conjugate transposes,
and it keeps the trace. It goes the other way from `Matrix.submatrix`, which reads a smaller
matrix off a larger one.

## ii. Key results

- `Matrix.extendByZero` : the extension of a square matrix by zero along an injective map of
  indices.
- `Matrix.extendByZero_apply_apply` : its entries between indices in the image of the map.
- `Matrix.extendByZero_mul` : it respects products.
- `Matrix.trace_extendByZero` : it keeps the trace.

## iii. Table of contents

- A. The extension by zero
- B. Its entries
- C. Sums, products, adjoints and traces

## iv. References

There are no references for this file.

-/

@[expose] public section

namespace Matrix

variable {m n α : Type*} [Fintype m] [DecidableEq n]

/-!

## A. The extension by zero

-/

/-- The extension by zero of an `m × m` matrix `M` along an injective map `e` from `m` to `n`. It is
  the `n × n` matrix with the entry `M a b` between `e a` and `e b`, and zeros elsewhere. -/
def extendByZero [NonAssocSemiring α] (e : m ↪ n) (M : Matrix m m α) : Matrix n n α :=
  (1 : Matrix n n α).submatrix id e * M * (1 : Matrix n n α).submatrix e id

/-!

## B. Its entries

-/

/-- The extension of a matrix by zero has the entries of the matrix between the images of its
  indices. -/
@[simp]
lemma extendByZero_apply_apply [NonAssocSemiring α] (e : m ↪ n) (M : Matrix m m α) (a b : m) :
    extendByZero e M (e a) (e b) = M a b := by
  classical
  simp only [extendByZero, Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply,
    e.injective.eq_iff, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A row of a matrix extended by zero vanishes when its index is outside the image of the
  injective map. -/
lemma extendByZero_apply_eq_zero_of_notMem_range_left [NonAssocSemiring α] (e : m ↪ n)
    (M : Matrix m m α) {i : n} (hi : i ∉ Set.range e) (j : n) : extendByZero e M i j = 0 := by
  have h (a : m) : i ≠ e a := fun h => hi ⟨a, h.symm⟩
  simp [extendByZero, Matrix.mul_apply, Matrix.one_apply, h]

/-- A column of a matrix extended by zero vanishes when its index is outside the image of the
  injective map. -/
lemma extendByZero_apply_eq_zero_of_notMem_range_right [NonAssocSemiring α] (e : m ↪ n)
    (M : Matrix m m α) (i : n) {j : n} (hj : j ∉ Set.range e) : extendByZero e M i j = 0 := by
  have h (a : m) : e a ≠ j := fun h => hj ⟨a, h⟩
  simp [extendByZero, Matrix.mul_apply, Matrix.one_apply, h]

/-!

## C. Sums, products, adjoints and traces

-/

/-- The extension by zero of a sum of matrices is the sum of their extensions. -/
lemma extendByZero_add [NonAssocSemiring α] (e : m ↪ n) (M N : Matrix m m α) :
    extendByZero e (M + N) = extendByZero e M + extendByZero e N := by
  simp [extendByZero, Matrix.mul_add, Matrix.add_mul]

/-- The extension by zero of a difference of matrices is the difference of their extensions. -/
lemma extendByZero_sub [Ring α] (e : m ↪ n) (M N : Matrix m m α) :
    extendByZero e (M - N) = extendByZero e M - extendByZero e N := by
  simp [extendByZero, Matrix.mul_sub, Matrix.sub_mul]

/-- The extension by zero of a scalar multiple of a matrix is the same multiple of its
  extension. -/
lemma extendByZero_smul [CommSemiring α] (e : m ↪ n) (c : α) (M : Matrix m m α) :
    extendByZero e (c • M) = c • extendByZero e M := by
  simp [extendByZero]

omit [Fintype m] in
/-- The rows of the identity matrix picked out by an injective map, times the columns it picks out,
  give the identity matrix. -/
private lemma one_submatrix_mul_one_submatrix_eq_one [Fintype n] [DecidableEq m]
    [NonAssocSemiring α] (e : m ↪ n) :
    (1 : Matrix n n α).submatrix e id * (1 : Matrix n n α).submatrix id e = 1 := by
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    submatrix_one _ e.injective]

/-- The extension by zero of a product of matrices is the product of their extensions. -/
lemma extendByZero_mul [Fintype n] [Semiring α] (e : m ↪ n) (M N : Matrix m m α) :
    extendByZero e (M * N) = extendByZero e M * extendByZero e N := by
  classical
  simp only [extendByZero, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix n n α).submatrix e id),
    one_submatrix_mul_one_submatrix_eq_one, Matrix.one_mul]

/-- The conjugate transpose of an extension by zero is the extension of the conjugate
  transpose. -/
lemma conjTranspose_extendByZero [Semiring α] [StarRing α] (e : m ↪ n) (M : Matrix m m α) :
    (extendByZero e M)ᴴ = extendByZero e Mᴴ := by
  simp [extendByZero, conjTranspose_mul, Matrix.mul_assoc]

/-- The extension of a matrix by zero has the same trace as the matrix. -/
@[simp]
lemma trace_extendByZero [Fintype n] [CommSemiring α] (e : m ↪ n) (M : Matrix m m α) :
    (extendByZero e M).trace = M.trace := by
  classical
  rw [extendByZero, trace_mul_comm, ← Matrix.mul_assoc, one_submatrix_mul_one_submatrix_eq_one,
    Matrix.one_mul]

end Matrix
