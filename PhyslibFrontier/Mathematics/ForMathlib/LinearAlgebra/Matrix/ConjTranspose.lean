/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-!

# The star of a matrix applied to a vector

## i. Overview

Over a commutative star ring, taking the star of the product `M *ᵥ v` of a matrix and a vector
is the same as applying the entrywise star `M.map star` of the matrix to the star of the vector.
Mathlib's `Matrix.star_mulVec` gives instead the form `star v ᵥ* Mᴴ`, with the vector on the left.

## ii. Key results

- `Matrix.star_mulVec_eq_map_star_mulVec` : `star (M *ᵥ v) = M.map star *ᵥ star v` for a matrix
  `M` and a vector `v`.

## iii. Table of contents

- A. The star of a matrix applied to a vector

## iv. References

* Wikipedia contributors, Conjugate transpose, section Properties, for the conjugate of a product
  of matrices. <https://en.wikipedia.org/wiki/Conjugate_transpose#Properties>.
  [ref: wikipedia_conjugate_transpose]

-/

@[expose] public section

namespace Matrix

/-!

## A. The star of a matrix applied to a vector

-/

variable {m n α : Type*} [Fintype n] [CommSemiring α] [StarRing α]

/-- The star of the product `M *ᵥ v` of a matrix `M` and a vector `v` is the entrywise star of
`M` applied to the star of `v`. -/
lemma star_mulVec_eq_map_star_mulVec (M : Matrix m n α) (v : n → α) :
    star (M *ᵥ v) = M.map star *ᵥ star v := by
  rw [star_mulVec, ← mulVec_transpose, conjTranspose_transpose]

end Matrix
