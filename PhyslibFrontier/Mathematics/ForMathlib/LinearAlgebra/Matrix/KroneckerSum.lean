/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.Kronecker
/-!

# The Kronecker sum of square matrices

## i. Overview

The Kronecker sum of square matrices `A` and `B` is `A ⊗ₖ 1 + 1 ⊗ₖ B`, where `⊗ₖ` is the Kronecker
product. Let `A` and `B` be infinitesimal generators, so that `exp A` and `exp B` act on two
spaces. The matrices `A ⊗ₖ 1` and `1 ⊗ₖ B` commute, so `exp (A ⊗ₖ 1 + 1 ⊗ₖ B) = exp A ⊗ₖ exp B`.
The Kronecker sum is therefore the generator acting on the tensor product of the two spaces. This
is how a Lie algebra acts on a tensor product of two representations.

Here we give its basic algebra. It is additive, and it commutes with transposes and conjugate
transposes. It turns commutators into commutators, and its traces are computed from those of `A`
and `B`. The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ A` of a matrix with itself commutes with exchanging the
two tensor factors. For a matrix `M` indexed by pairs, we write `i.swap` for the pair `i` with its
entries exchanged. Then `∑ i, M i i.swap` is the trace of `M` composed with the exchange of the two
tensor factors. We compute it for such a Kronecker sum, and for a product of three of them.

## ii. Key results

- `Matrix.kroneckerSum` : the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B`.
- `Matrix.kroneckerSum_mul_sub_mul` : the Kronecker sum of two commutators is the commutator of
  the Kronecker sums.
- `Matrix.submatrix_swap_kroneckerSum_self` : `A ⊗ₖ 1 + 1 ⊗ₖ A` commutes with exchanging the two
  tensor factors.
- `Matrix.trace_kroneckerSum_mul_mul` : the trace of a product of three Kronecker sums of
  traceless matrices.
- `Matrix.sum_kroneckerSum_apply_swap` : the trace of `A ⊗ₖ 1 + 1 ⊗ₖ A` composed with the
  exchange of the two tensor factors is `2 tr A`.
- `Matrix.sum_kroneckerSum_mul_mul_apply_swap` : the same trace for a product of three Kronecker
  sums `A ⊗ₖ 1 + 1 ⊗ₖ A`.
- `Matrix.eq_zero_of_kroneckerSum_eq_zero` : if the index types `m` and `n` of `A` and `B` are
  non-empty and `B` is traceless, the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` vanishes only if `A` and
  `B` both vanish.

## iii. Table of contents

- A. The Kronecker sum
- B. Algebraic properties
- C. Traces
- D. Vanishing Kronecker sums

## iv. References

* Wikipedia contributors, Kronecker product, section "Relations to other matrix operations",
  item "Kronecker sum and exponentiation",
  https://en.wikipedia.org/wiki/Kronecker_product#Relations_to_other_matrix_operations
  [ref: wikipedia_kronecker_product]

-/

@[expose] public section

namespace Matrix

open scoped Kronecker

variable {R m n : Type*} [DecidableEq m] [DecidableEq n] [CommRing R]

/-!

## A. The Kronecker sum

-/

/-- The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of the square matrices `A` and `B`. -/
def kroneckerSum (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

/-- Let `A` and `B` be square matrices indexed by `m` and `n`. The entry of their Kronecker sum
  at row `(i₁, i₂)` and column `(j₁, j₂)` is `A i₁ j₁ δ_{i₂ j₂} + δ_{i₁ j₁} B i₂ j₂`. -/
lemma kroneckerSum_apply (A : Matrix m m R) (B : Matrix n n R) (i j : m × n) :
    kroneckerSum A B i j =
      A i.1 j.1 * (1 : Matrix n n R) i.2 j.2 + (1 : Matrix m m R) i.1 j.1 * B i.2 j.2 :=
  rfl

/-!

## B. Algebraic properties

-/

/-- The Kronecker sum is additive in both matrices together. -/
lemma kroneckerSum_add (A A' : Matrix m m R) (B B' : Matrix n n R) :
    kroneckerSum (A + A') (B + B') = kroneckerSum A B + kroneckerSum A' B' := by
  simp only [kroneckerSum, add_kronecker, kronecker_add]
  abel

/-- Scaling both matrices by the same scalar `s` scales their Kronecker sum by `s`. -/
lemma kroneckerSum_smul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (s : S) (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum (s • A) (s • B) = s • kroneckerSum A B := by
  simp only [kroneckerSum, smul_kronecker, kronecker_smul, smul_add]

/-- Negating both matrices negates their Kronecker sum. -/
lemma kroneckerSum_neg (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum (-A) (-B) = -kroneckerSum A B := by
  refine Matrix.ext fun i j => ?_
  simp only [kroneckerSum_apply, Matrix.neg_apply]
  ring

/-- The transpose of a Kronecker sum is the Kronecker sum of the transposes. -/
lemma transpose_kroneckerSum (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B)ᵀ = kroneckerSum Aᵀ Bᵀ := by
  refine Matrix.ext fun i j => ?_
  simp only [transpose_apply, kroneckerSum_apply, Matrix.one_apply, eq_comm]

/-- The conjugate transpose of a Kronecker sum is the Kronecker sum of the conjugate
  transposes. -/
lemma conjTranspose_kroneckerSum [StarRing R] (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B)ᴴ = kroneckerSum Aᴴ Bᴴ := by
  simp only [kroneckerSum, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one]

/-- The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ A` of a square matrix `A` with itself commutes with the
  exchange of the two tensor factors. -/
lemma submatrix_swap_kroneckerSum_self (A : Matrix m m R) :
    (kroneckerSum A A).submatrix Prod.swap Prod.swap = kroneckerSum A A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [submatrix_apply, kroneckerSum_apply, Prod.swap_prod_mk]
  ring

variable [Fintype m] [Fintype n]

/-- The Kronecker sum of two commutators is the commutator of the Kronecker sums. -/
lemma kroneckerSum_mul_sub_mul (A A' : Matrix m m R) (B B' : Matrix n n R) :
    kroneckerSum (A * A' - A' * A) (B * B' - B' * B) =
      kroneckerSum A B * kroneckerSum A' B' - kroneckerSum A' B' * kroneckerSum A B := by
  simp only [kroneckerSum, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
  ring

/-!

## C. Traces

-/

/-- The trace of the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of square matrices `A` and `B`, indexed by
  `m` and `n`, is `card n * tr A + card m * tr B`. -/
lemma trace_kroneckerSum (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B).trace = Fintype.card n * A.trace + Fintype.card m * B.trace := by
  rw [kroneckerSum, trace_add, trace_kronecker, trace_kronecker, trace_one, trace_one, mul_comm]

/-- Let `A₁, A₂, A₃` be traceless square matrices indexed by `m`, and `B₁, B₂, B₃` traceless
  square matrices indexed by `n`. The trace of the product of the Kronecker sums
  `Aᵢ ⊗ₖ 1 + 1 ⊗ₖ Bᵢ` is `card n * tr (A₁ A₂ A₃) + card m * tr (B₁ B₂ B₃)`. Every mixed term
  contains the trace of one of the matrices, so it vanishes. -/
lemma trace_kroneckerSum_mul_mul {A₁ A₂ A₃ : Matrix m m R} {B₁ B₂ B₃ : Matrix n n R}
    (hA₁ : A₁.trace = 0) (hA₂ : A₂.trace = 0) (hA₃ : A₃.trace = 0) (hB₁ : B₁.trace = 0)
    (hB₂ : B₂.trace = 0) (hB₃ : B₃.trace = 0) :
    (kroneckerSum A₁ B₁ * kroneckerSum A₂ B₂ * kroneckerSum A₃ B₃).trace =
      Fintype.card n * (A₁ * A₂ * A₃).trace + Fintype.card m * (B₁ * B₂ * B₃).trace := by
  simp only [kroneckerSum, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, trace_add,
    trace_kronecker, trace_one, hA₁, hA₂, hA₃, hB₁, hB₂, hB₃, mul_zero, zero_mul, add_zero,
    zero_add]
  ring

/-- For a square matrix `A`, the trace `∑ i, (A ⊗ₖ 1 + 1 ⊗ₖ A) i i.swap` of the Kronecker sum
  composed with the exchange of the two tensor factors is `2 tr A`. Here `i.swap` is the pair `i`
  with its two entries exchanged. -/
lemma sum_kroneckerSum_apply_swap (A : Matrix m m R) :
    ∑ i : m × m, kroneckerSum A A i i.swap = 2 * A.trace := by
  simp only [kroneckerSum, Matrix.add_apply, Finset.sum_add_distrib, sum_kronecker_apply_swap,
    mul_one, one_mul, two_mul]

/-- For square matrices `A`, `B` and `C`, let `M` be the product of the Kronecker sums
  `A ⊗ₖ 1 + 1 ⊗ₖ A`, `B ⊗ₖ 1 + 1 ⊗ₖ B` and `C ⊗ₖ 1 + 1 ⊗ₖ C`. The trace `∑ i, M i i.swap` of `M`
  composed with the exchange of the two tensor factors is `6 tr (A B C) + 2 tr (A C B)`. Here
  `i.swap` is the pair `i` with its two entries exchanged. -/
lemma sum_kroneckerSum_mul_mul_apply_swap (A B C : Matrix m m R) :
    ∑ i : m × m, (kroneckerSum A A * kroneckerSum B B * kroneckerSum C C) i i.swap =
      6 * (A * B * C).trace + 2 * (A * C * B).trace := by
  simp only [kroneckerSum, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul,
    Matrix.add_apply, Finset.sum_add_distrib, sum_kronecker_apply_swap]
  rw [trace_mul_cycle (A := B) (B := C) (C := A), trace_mul_comm C (A * B),
    trace_mul_comm B (A * C), ← mul_assoc]
  ring

/-!

## D. Vanishing Kronecker sums

If `A ⊗ₖ 1 + 1 ⊗ₖ B` vanishes, summing its entries `((i, k), (j, k))` over `k` gives
`card n • A + tr(B) • 1 = 0`. When `B` is traceless, this forces `A = 0`, and then `1 ⊗ₖ B = 0`
forces `B = 0`.

-/

omit [Fintype m] in
/-- Let `A` and `B` be square matrices with non-empty index types `m` and `n`, and let `B` be
  traceless. Then the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` vanishes only if both `A` and `B`
  vanish. -/
lemma eq_zero_of_kroneckerSum_eq_zero [IsDomain R] [CharZero R] [Nonempty m] [Nonempty n]
    {A : Matrix m m R} {B : Matrix n n R} (hB : B.trace = 0) (h : kroneckerSum A B = 0) :
    A = 0 ∧ B = 0 := by
  have hA : A = 0 := by
    refine Matrix.ext fun i j => ?_
    have hk (k : n) : A i j + (1 : Matrix m m R) i j * B k k = 0 := by
      have h' := congrFun (congrFun h (i, k)) (j, k)
      simpa only [kroneckerSum_apply, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] using h'
    have hsum := Finset.sum_eq_zero (s := Finset.univ) fun k _ => hk k
    have hB' : ∑ k, B k k = 0 := hB
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hB', mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
      Fintype.card_ne_zero, false_or] at hsum
    simpa using hsum
  refine ⟨hA, Matrix.ext fun k l => ?_⟩
  have i : m := Classical.arbitrary m
  have h' := congrFun (congrFun h (i, k)) (i, l)
  simpa [kroneckerSum_apply, hA] using h'

end Matrix
