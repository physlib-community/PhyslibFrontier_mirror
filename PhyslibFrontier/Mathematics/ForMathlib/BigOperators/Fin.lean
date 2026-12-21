/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
/-!

# Sums over ordered pairs of indices in `Fin (n + 1)`

## i. Overview

Sums over pairs `i < j` of indices, `∑ i, ∑ j ∈ Ioi i, f i j`, appear whenever an expression in
`n` terms is expanded into pairs, for example a bilinear form evaluated on a sum of `n` vectors.
Proofs about them go by induction on `n`. The induction step splits
off the pairs that contain the first index `0`, and shifts the remaining indices down by one. This
module proves that step once.

## ii. Key results

- `Fin.prod_univ_prod_Ioi_succ` : a product over pairs `i < j` in `Fin (n + 1)` splits into the
  pairs with `i = 0` and the pairs of successors.
- `Fin.sum_univ_sum_Ioi_succ` : the same for sums.

## iii. Table of contents

- A. Splitting off the first index

## iv. References

* None.

-/

@[expose] public section

namespace Fin

/-!

## A. Splitting off the first index

-/

/-- A product over the pairs `i < j` of indices in `Fin (n + 1)` is the product over the pairs
`0 < j`, times the product over the pairs `i.succ < j.succ` with `i < j` in `Fin n`. -/
@[to_additive /-- A sum over the pairs `i < j` of indices in `Fin (n + 1)` is the sum over the pairs
`0 < j`, plus the sum over the pairs `i.succ < j.succ` with `i < j` in `Fin n`. -/]
lemma prod_univ_prod_Ioi_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    ∏ i, ∏ j ∈ Finset.Ioi i, f i j =
      (∏ j : Fin n, f 0 j.succ) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i.succ j.succ := by
  rw [prod_univ_succ, prod_Ioi_zero]
  simp only [prod_Ioi_succ]

end Fin
