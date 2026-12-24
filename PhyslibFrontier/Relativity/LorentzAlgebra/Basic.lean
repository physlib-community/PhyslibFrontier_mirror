/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basic
/-!

# The Lorentz algebra with a lowered index

## i. Overview

Physlib's Lorentz algebra `lorentzAlgebra` consists of the real `4 × 4` matrices `X` with
`Xᵀ η = -η X`, where `η` is the Minkowski matrix. These are the generators of Lorentz
transformations acting on four-vectors.

Lowering the first index of a generator with the Minkowski metric gives the entries
`minkowskiMatrix ν ν * X.1 ν μ`. The defining condition says exactly that this lowered matrix is
antisymmetric. This is the familiar statement that the Lorentz generators `M_{νμ}` are
antisymmetric in their two indices. It is why a generator has six independent entries, three
for boosts and three for rotations.

Contracting this antisymmetric matrix with a symmetric one gives zero. For example, this shows
that the square of the Pauli–Lubanski vector commutes with the generators of the little group
(`lorentzAlgebra.commute_pauliLubanskiSquare_of_mulVec_eq_zero`).

## ii. Key results

- `lorentzAlgebra.minkowskiMatrix_mul_apply_eq_neg` : a Lorentz generator with its first index
  lowered is antisymmetric.
- `lorentzAlgebra.sum_sum_minkowskiMatrix_mul_smul_eq_zero` : its contraction with a symmetric
  family vanishes.

## iii. Table of contents

- A. Antisymmetry with a lowered index

## iv. References

* Wikipedia contributors, Lorentz group, section Lie algebra (the condition `η X η = -Xᵀ` on
  the generators).
  <https://en.wikipedia.org/wiki/Lorentz_group#Lie_algebra>. [ref: wikipedia_lorentz_group]

-/

@[expose] public section

open Matrix

namespace lorentzAlgebra

/-!

## A. Antisymmetry with a lowered index

-/

/-- A Lorentz generator `X` with its first index lowered by the Minkowski metric is
antisymmetric. The entry `minkowskiMatrix ν ν * X.1 ν μ` is minus the entry with the two indices
swapped. -/
lemma minkowskiMatrix_mul_apply_eq_neg (X : lorentzAlgebra) (ν μ : Fin 1 ⊕ Fin 3) :
    minkowskiMatrix ν ν * X.1 ν μ = -(minkowskiMatrix μ μ * X.1 μ ν) := by
  have h := congrFun (congrFun (transpose_eta X) μ) ν
  rw [minkowskiMatrix.as_diagonal] at h ⊢
  simp only [mul_diagonal, diagonal_mul, transpose_apply, neg_mul, Matrix.neg_apply,
    diagonal_apply_eq] at h ⊢
  linarith

/-- Contracting a Lorentz generator `X`, with its first index lowered, against a family `S μ ν`
that is symmetric in its two indices gives zero. The sum over `μ` and `ν` of
`minkowskiMatrix μ μ * X.1 μ ν` times `S μ ν` vanishes. For `S μ ν = v μ v ν` this says that the
generator keeps the Minkowski square of the four-vector `v` fixed. -/
lemma sum_sum_minkowskiMatrix_mul_smul_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (X : lorentzAlgebra) (S : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → M) (hS : ∀ μ ν, S μ ν = S ν μ) :
    ∑ μ, ∑ ν, (minkowskiMatrix μ μ * X.1 μ ν) • S μ ν = 0 := by
  have hneg : ∑ μ, ∑ ν, (minkowskiMatrix μ μ * X.1 μ ν) • S μ ν =
      -∑ μ, ∑ ν, (minkowskiMatrix μ μ * X.1 μ ν) • S μ ν := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [minkowskiMatrix_mul_apply_eq_neg X μ ν, neg_smul, hS]
  have h2 : (2 : ℝ) • ∑ μ, ∑ ν, (minkowskiMatrix μ μ * X.1 μ ν) • S μ ν = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hneg]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end lorentzAlgebra
