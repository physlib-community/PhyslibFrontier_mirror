/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.BigOperators.Fin
import Mathlib.Tactic.Abel
/-!

# A bilinear form on a sum of vectors

## i. Overview

For a bilinear form `B` and vectors `y₁, …, yₙ`, the value `B(y₁ + ⋯ + yₙ, y₁ + ⋯ + yₙ)` expands
into the diagonal terms `B(yᵢ, yᵢ)` and one symmetrised term `B(yᵢ, yⱼ) + B(yⱼ, yᵢ)` for each pair
`i < j`. Mathlib has this for quadratic maps (`QuadraticMap.map_sum`), with the pairs indexed by
`Sym2`. This module states it for a bilinear form, not necessarily symmetric, with the pairs
written as `i < j` in `Fin n`. This indexing matches other sums over ordered pairs in `Fin n`, and
it suits induction on `n` through `Fin.sum_univ_sum_Ioi_succ`.

## ii. Key results

- `LinearMap.BilinForm.apply_sum_sum` : `B(Σᵢ yᵢ, Σᵢ yᵢ)` as a sum of diagonal terms and
  symmetrised pair terms.

## iii. Table of contents

- A. Bilinear forms on sums of vectors

## iv. References

* None.

-/

@[expose] public section

namespace LinearMap.BilinForm

/-!

## A. Bilinear forms on sums of vectors

-/

/-- For a bilinear form `B` and vectors `y₁, …, yₙ`,
`B(Σᵢ yᵢ, Σᵢ yᵢ) = Σᵢ B(yᵢ, yᵢ) + Σ_{i<j} (B(yᵢ, yⱼ) + B(yⱼ, yᵢ))`. -/
lemma apply_sum_sum {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) {n : ℕ} (y : Fin n → M) :
    B (∑ i, y i) (∑ i, y i) =
      ∑ i, B (y i) (y i) + ∑ i, ∑ j ∈ Finset.Ioi i, (B (y i) (y j) + B (y j) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, add_left, add_right, add_right, ih, LinearMap.map_sum₂, map_sum,
      Fin.sum_univ_succ, Fin.sum_univ_sum_Ioi_succ]
    simp only [Finset.sum_add_distrib]
    abel

end LinearMap.BilinForm
