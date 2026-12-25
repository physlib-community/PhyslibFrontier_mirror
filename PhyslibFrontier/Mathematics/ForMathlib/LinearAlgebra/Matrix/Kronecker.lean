/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
/-!

# The Kronecker product composed with the exchange of the tensor factors

## i. Overview

The Kronecker product `A ⊗ₖ B` of two square matrices indexed by `m` acts on tensors `v ⊗ w` of
two vectors indexed by `m`. Its rows and columns are indexed by pairs `i : m × m`. We write
`i.swap` for the pair `i` with its two entries exchanged. The sum `∑ i, (A ⊗ₖ B) i i.swap` is the
trace of `A ⊗ₖ B` composed with the exchange of the two tensor factors. It equals `tr (A B)`.

## ii. Key results

- `Matrix.sum_kronecker_apply_swap` : the trace of `A ⊗ₖ B` composed with the exchange of the two
  tensor factors is `tr (A B)`.

## iii. Table of contents

- A. Traces composed with the exchange of the tensor factors

## iv. References

* Wikipedia contributors, Kronecker product, section "Relations to other matrix operations",
  https://en.wikipedia.org/wiki/Kronecker_product#Relations_to_other_matrix_operations
  [ref: wikipedia_kronecker_product]

-/

@[expose] public section

namespace Matrix

open scoped Kronecker

variable {R m : Type*} [NonUnitalNonAssocSemiring R] [Fintype m]

/-!

## A. Traces composed with the exchange of the tensor factors

-/

/-- For square matrices `A` and `B`, the trace `∑ i, (A ⊗ₖ B) i i.swap` of their Kronecker
  product composed with the exchange of the two tensor factors is `tr (A B)`. Here `i.swap` is the
  pair `i` with its two entries exchanged. -/
lemma sum_kronecker_apply_swap (A B : Matrix m m R) :
    ∑ i : m × m, (A ⊗ₖ B) i i.swap = (A * B).trace := by
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap, trace,
    diag_apply]
  exact Finset.sum_congr rfl fun i _ => (Matrix.mul_apply).symm

end Matrix
