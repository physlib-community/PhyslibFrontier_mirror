/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhyslibFrontier.Mathematics.ForMathlib.BigOperators.Prod
public import PhyslibFrontier.Mathematics.ForMathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
/-!

# Matrices acting on antisymmetric tensors

## i. Overview

Let `K` be a square matrix indexed by `α × α`, acting on the tensors `v ⊗ w` of two vectors
indexed by `α`. We write `p.swap` for the pair `p` with its two entries exchanged. Suppose `K`
commutes with exchanging the two factors, that is `K.submatrix Prod.swap Prod.swap = K`, or
`K p.swap q.swap = K p q` for all pairs `p` and `q`. Then `K` maps antisymmetric tensors to
antisymmetric tensors. Let `e_i` be the standard basis vector at the index `i`. For a linear order
on `α`, the antisymmetric tensors have the basis
`e_i ∧ e_j = e_i ⊗ e_j - e_j ⊗ e_i` with `i < j`. In it, `K` acts by the matrix
`Matrix.restrictAntisymmetric K`, indexed by the pairs `i < j`, with entries
`K (i, j) (k, l) - K (i, j) (l, k)`.

For a square matrix `A`, the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ A` commutes with the exchange. Its
restriction is the action of `A` on the exterior square of `α → R`.

## ii. Key results

- `Matrix.restrictAntisymmetric` : the matrix by which `K` acts on antisymmetric tensors.
- `Matrix.restrictAntisymmetric_mul` : restricting is multiplicative.
- `Matrix.two_mul_trace_restrictAntisymmetric` : twice its trace is
  `tr K - ∑ p, K p p.swap`.

## iii. Table of contents

- A. The restriction to antisymmetric tensors
- B. Products
- C. Traces

## iv. References

* Wikipedia contributors, Exterior algebra, section "Functoriality" (the map induced by a
  linear map on the exterior powers),
  https://en.wikipedia.org/wiki/Exterior_algebra#Functoriality, and section "Alternating tensor
  algebra" (the exterior power as the antisymmetric tensors),
  https://en.wikipedia.org/wiki/Exterior_algebra#Alternating_tensor_algebra.
  [ref: wikipedia_exterior_algebra]

-/

@[expose] public section

namespace Matrix

variable {R α : Type*} [LinearOrder α]

/-!

## A. The restriction to antisymmetric tensors

-/

/-- The matrix by which a matrix `K`, indexed by pairs `α × α`, acts on the antisymmetric tensors
  `e_i ⊗ e_j - e_j ⊗ e_i` with `i < j`. Here `e_i` is the standard basis vector of `α → R` at the
  index `i`. Its entry at `(i, j)` and `(k, l)` is
  `K (i, j) (k, l) - K (i, j) (l, k)`. It is the action of `K` when `K` commutes with the exchange
  of the two tensor factors. -/
def restrictAntisymmetric [Sub R] (K : Matrix (α × α) (α × α) R) :
    Matrix {p : α × α // p.1 < p.2} {p : α × α // p.1 < p.2} R :=
  fun s t => K s t - K s t.1.swap

lemma restrictAntisymmetric_apply [Sub R] (K : Matrix (α × α) (α × α) R)
    (s t : {p : α × α // p.1 < p.2}) :
    restrictAntisymmetric K s t = K s t - K s t.1.swap := rfl

@[simp]
lemma restrictAntisymmetric_add [AddCommGroup R] (K K' : Matrix (α × α) (α × α) R) :
    restrictAntisymmetric (K + K') = restrictAntisymmetric K + restrictAntisymmetric K' := by
  ext s t
  simp only [restrictAntisymmetric_apply, Matrix.add_apply]
  abel

@[simp]
lemma restrictAntisymmetric_sub [AddCommGroup R] (K K' : Matrix (α × α) (α × α) R) :
    restrictAntisymmetric (K - K') = restrictAntisymmetric K - restrictAntisymmetric K' := by
  ext s t
  simp only [restrictAntisymmetric_apply, Matrix.sub_apply]
  abel

@[simp]
lemma restrictAntisymmetric_smul [AddGroup R] {S : Type*} [Monoid S] [DistribMulAction S R] (c : S)
    (K : Matrix (α × α) (α × α) R) :
    restrictAntisymmetric (c • K) = c • restrictAntisymmetric K := by
  ext s t
  simp only [restrictAntisymmetric_apply, Matrix.smul_apply, smul_sub]

/-- The conjugate transpose of the restriction of a matrix commuting with the exchange of the
  tensor factors is the restriction of its conjugate transpose. -/
lemma conjTranspose_restrictAntisymmetric [AddGroup R] [StarAddMonoid R]
    {K : Matrix (α × α) (α × α) R} (hK : K.submatrix Prod.swap Prod.swap = K) :
    (restrictAntisymmetric K)ᴴ = restrictAntisymmetric Kᴴ := by
  ext s t
  simp only [conjTranspose_apply, restrictAntisymmetric_apply, star_sub]
  rw [← congrFun₂ hK t.1.swap s.1, submatrix_apply, Prod.swap_swap]

/-!

## B. Products

-/

/-- Let `A` and `B` be square matrices indexed by pairs `α × α`, with `B` commuting with the
  exchange of the two tensor factors. The restriction of `A * B` to antisymmetric tensors is the
  product of the restrictions of `A` and `B`. -/
lemma restrictAntisymmetric_mul [Ring R] [Fintype α] (A : Matrix (α × α) (α × α) R)
    {B : Matrix (α × α) (α × α) R} (hB : B.submatrix Prod.swap Prod.swap = B) :
    restrictAntisymmetric (A * B) = restrictAntisymmetric A * restrictAntisymmetric B := by
  ext s u
  have hB' (p q : α × α) : B p.swap q.swap = B p q := congrFun₂ hB p q
  have hC (p : α × α) : B p.swap u - B p.swap u.1.swap = -(B p u - B p u.1.swap) := by
    have h : B p.swap u = B p u.1.swap := by simpa using hB' p u.1.swap
    rw [h, hB' p u, neg_sub]
  have hdiag (i : α) : B (i, i) u - B (i, i) u.1.swap = 0 :=
    sub_eq_zero.mpr (by simpa using hB' (i, i) u.1.swap)
  rw [restrictAntisymmetric_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub, restrictAntisymmetric_apply]
  rw [Fintype.sum_prod_type_eq_sum_subtype_lt_add_sum_diag]
  simp only [hdiag, mul_zero, Finset.sum_const_zero, add_zero, hC, sub_mul]
  exact Finset.sum_congr rfl fun t _ => by noncomm_ring

/-!

## C. Traces

-/

/-- Let `K` be a square matrix indexed by pairs `α × α` that commutes with the exchange of the
  two tensor factors. Twice the trace of its restriction to antisymmetric tensors is
  `tr K - ∑ p, K p p.swap`, where `p.swap` is the pair `p` with its two entries exchanged. -/
lemma two_mul_trace_restrictAntisymmetric [Ring R] [Fintype α] {K : Matrix (α × α) (α × α) R}
    (hK : K.submatrix Prod.swap Prod.swap = K) :
    2 * (restrictAntisymmetric K).trace = K.trace - ∑ p, K p p.swap := by
  have hK' (p q : α × α) : K p.swap q.swap = K p q := congrFun₂ hK p q
  simp only [trace, diag_apply, restrictAntisymmetric_apply]
  rw [Fintype.sum_prod_type_eq_sum_subtype_lt_add_sum_diag (fun p => K p p),
    Fintype.sum_prod_type_eq_sum_subtype_lt_add_sum_diag (fun p => K p p.swap)]
  simp only [hK', Prod.swap_prod_mk, Finset.mul_sum, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by noncomm_ring

end Matrix
