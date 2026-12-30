/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
/-!

# Trace inequalities for symmetric matrices

## i. Overview

For a symmetric matrix over a linearly ordered commutative ring, the trace of its
square is the sum of the squares of all entries. This controls the sum of the diagonal
entries even when the matrix is not positive definite.

## ii. Key results

- `Matrix.IsSymm.trace_sq_le_card_mul_trace_mul` : a dimension-dependent trace bound.

## iii. Table of contents

- A. Trace bound

## iv. References

-/

@[expose] public section

namespace Matrix

/-!

## A. Trace bound

-/

/-- The square of the trace of a symmetric matrix is bounded by the dimension times
 the trace of its square. -/
lemma IsSymm.trace_sq_le_card_mul_trace_mul {ι α : Type*} [Fintype ι]
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {A : Matrix ι ι α} (h : A.IsSymm) :
    A.trace ^ 2 ≤ Fintype.card ι * (A * A).trace := by
  classical
  calc
    _ ≤ (Fintype.card ι : α) * ∑ i, A i i ^ 2 := by
      simpa only [trace, diag_apply, Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => A i i))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply, sq]
      refine Finset.single_le_sum (f := fun j => A i j * A j i) ?_ (Finset.mem_univ i)
      intro j _
      rw [h.apply i j]
      exact mul_self_nonneg _

end Matrix
