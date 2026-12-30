/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Star.StarAlgHom
/-!

# Kronecker products of matrices

## i. Overview

The Kronecker product `A ⊗ₖ B` of two square matrices indexed by `m` acts on tensors `v ⊗ w` of
two vectors indexed by `m`. Its rows and columns are indexed by pairs `i : m × m`. We write
`i.swap` for the pair `i` with its two entries exchanged. The sum `∑ i, (A ⊗ₖ B) i i.swap` is the
trace of `A ⊗ₖ B` composed with the exchange of the two tensor factors. It equals `tr (A B)`.

Putting the identity on either factor gives a unital ⋆-homomorphism. Every matrix on the
tensor product is a sum of Kronecker products.

## ii. Key results

- `Matrix.kroneckerOneStarAlgHom` and `Matrix.oneKroneckerStarAlgHom` put a matrix on one
  tensor factor and the identity on the other.

- `Matrix.sum_kronecker_apply_swap` : the trace of `A ⊗ₖ B` composed with the exchange of the two
  tensor factors is `tr (A B)`.

## iii. Table of contents

- A. Traces composed with the exchange of the tensor factors
- B. Actions on individual tensor factors
- C. Induction on Kronecker products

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

/-! ## B. Actions on individual tensor factors -/

section

variable {S : Type*} [CommSemiring S] [StarRing S] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The action of a matrix on the first tensor factor as a unital ⋆-homomorphism. -/
def kroneckerOneStarAlgHom (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Matrix ι ι S →⋆ₐ[S] Matrix (ι × κ) (ι × κ) S where
  toFun A := A ⊗ₖ 1
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul, mul_one]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

@[simp] lemma kroneckerOneStarAlgHom_apply (A : Matrix ι ι S) :
    kroneckerOneStarAlgHom κ A = A ⊗ₖ (1 : Matrix κ κ S) := rfl

/-- The action of a matrix on the second tensor factor as a unital ⋆-homomorphism. -/
def oneKroneckerStarAlgHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix κ κ S →⋆ₐ[S] Matrix (ι × κ) (ι × κ) S where
  toFun B := 1 ⊗ₖ B
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul, mul_one]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' B := by simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

@[simp] lemma oneKroneckerStarAlgHom_apply (B : Matrix κ κ S) :
    oneKroneckerStarAlgHom ι B = (1 : Matrix ι ι S) ⊗ₖ B := rfl

end

/-! ## C. Induction on Kronecker products -/

/-- An additive property of matrices on a tensor product follows from its values on simple
Kronecker products. -/
@[elab_as_elim] lemma kronecker_induction_on {S ι κ : Type*} [Semiring S]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix (ι × κ) (ι × κ) S → Prop} (M : Matrix (ι × κ) (ι × κ) S)
    (hadd : ∀ A B, P A → P B → P (A + B))
    (hk : ∀ (A : Matrix ι ι S) (B : Matrix κ κ S), P (A ⊗ₖ B)) : P M := by
  have hz : P 0 := by simpa only [zero_kronecker] using hk 0 0
  rw [matrix_eq_sum_single M]
  refine Finset.sum_induction _ _ hadd hz fun i _ => ?_
  refine Finset.sum_induction _ _ hadd hz fun j _ => ?_
  simpa only [single_kronecker_single, mul_one] using
    hk (single i.1 j.1 (M i j)) (single i.2 j.2 1)

end Matrix
