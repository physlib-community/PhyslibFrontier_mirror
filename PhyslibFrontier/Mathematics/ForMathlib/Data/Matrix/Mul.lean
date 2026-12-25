/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Prod
/-!

# Products of matrices commuting with the exchange of tensor factors

## i. Overview

A square matrix indexed by pairs `α × α` acts on tensors `v ⊗ w` of two vectors indexed by `α`.
It commutes with exchanging the two tensor factors when `A.submatrix Prod.swap Prod.swap = A`.
A product of two such matrices commutes with the exchange too.

## ii. Key results

- `Matrix.submatrix_swap_mul_of_submatrix_swap` : a product of matrices commuting with the
  exchange commutes with it.

## iii. Table of contents

- A. Products

## iv. References

* None.

-/

@[expose] public section

namespace Matrix

variable {R α : Type*} [NonUnitalNonAssocSemiring R] [Fintype α]

/-!

## A. Products

-/

/-- Let `A` and `B` be square matrices indexed by pairs `α × α` that both commute with the
  exchange of the two tensor factors. Then their product `A * B` commutes with it too. -/
lemma submatrix_swap_mul_of_submatrix_swap {A B : Matrix (α × α) (α × α) R}
    (hA : A.submatrix Prod.swap Prod.swap = A) (hB : B.submatrix Prod.swap Prod.swap = B) :
    (A * B).submatrix Prod.swap Prod.swap = A * B := by
  rw [← submatrix_mul_equiv A B _ (Equiv.prodComm _ _), Equiv.coe_prodComm, hA, hB]

end Matrix
