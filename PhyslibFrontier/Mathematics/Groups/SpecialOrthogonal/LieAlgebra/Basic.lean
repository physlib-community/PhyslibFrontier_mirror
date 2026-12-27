/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
/-!

# The Lie algebra `so(n)` in the hermitian presentation

## i. Overview

As for `su(n)` in `SULieAlgebra`, the generators of the rotation group are taken hermitian, with a
generator `X` giving the rotations `exp(i θ X)`. These are real matrices when `X` is imaginary. So
`so(n)` consists of the hermitian `n × n` matrices `X` with `Xᵀ = -X`, with the bracket
`⁅X, Y⁆ = i (X Y - Y X)`. It is defined here as a subalgebra of `su(n)`.

Multiplying a generator by `i` gives a real antisymmetric matrix, an element of Mathlib's
`LieAlgebra.Orthogonal.so`. That the two presentations are isomorphic Lie algebras is
`SOLieAlgebra.equivOrthogonal`.

## ii. Key results

- `SOLieAlgebra n` : the Lie algebra `so(n)`, as a real Lie algebra.
- `SOLieAlgebra.re_val_apply` : the entries of a generator are imaginary.

## iii. Table of contents

- A. The Lie algebra

## iv. References

* Wikipedia contributors, Orthogonal group, section Lie algebra (the Lie algebra of the rotation
  group consists of the antisymmetric matrices).
  <https://en.wikipedia.org/wiki/Orthogonal_group#Lie_algebra>. [ref: wikipedia_orthogonal_group]
* H. Georgi, Lie Algebras in Particle Physics, 2nd ed., chapter 19, "The Classical Groups",
  pp. 237–243 (the orthogonal algebras). <https://doi.org/10.1201/9780429499210-20>.
  [ref: georgi_lie_algebras]

-/

@[expose] public section

open Matrix Complex

namespace SOLieAlgebra

variable {n : ℕ}

/-!

## A. The Lie algebra

-/

/-- The Lie algebra `so(n)` as a subalgebra of `su(n)`. It consists of the generators `X` of
  `su(n)` with `Xᵀ = -X`. -/
def lieSubalgebra (n : ℕ) : LieSubalgebra ℝ (SULieAlgebra n ℂ) where
  carrier := {X | X.1ᵀ = -X.1}
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Submodule.coe_add, transpose_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' r X hX := by
    rw [Set.mem_ofPred_eq] at hX ⊢
    rw [Submodule.coe_smul, transpose_smul, hX, smul_neg]
  lie_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq] at hX hY ⊢
    rw [SULieAlgebra.val_bracket, transpose_smul, transpose_sub, transpose_mul, transpose_mul,
      hX, hY, neg_mul_neg, neg_mul_neg, ← smul_neg, neg_sub]

/-- The Lie algebra `so(n)` of the rotation group, in the hermitian presentation. -/
abbrev _root_.SOLieAlgebra (n : ℕ) : Type := ↥(lieSubalgebra n)

/-- A generator `X` of `su(n)` is in `so(n)` exactly when `Xᵀ = -X`. -/
lemma mem_lieSubalgebra_iff (X : SULieAlgebra n ℂ) : X ∈ lieSubalgebra n ↔ X.1ᵀ = -X.1 := Iff.rfl

/-- The matrix of a generator of `so(n)` is antisymmetric. -/
lemma transpose_val (X : SOLieAlgebra n) : X.1.1ᵀ = -X.1.1 := X.2

/-- The diagonal entries of a generator of `so(n)` vanish. -/
@[simp]
lemma val_apply_self (X : SOLieAlgebra n) (a : Fin n) : X.1.1 a a = 0 :=
  CharZero.eq_neg_self_iff.mp (congrFun (congrFun (transpose_val X) a) a)

/-- Every entry of a generator of `so(n)` is imaginary. -/
@[simp]
lemma re_val_apply (X : SOLieAlgebra n) (a b : Fin n) : (X.1.1 a b).re = 0 := by
  have h : star (X.1.1 a b) = -X.1.1 a b :=
    (congrFun (congrFun X.1.star_val_eq b) a).trans (congrFun (congrFun (transpose_val X) a) b)
  have h' := congrArg Complex.re h
  rw [star_def, conj_re, neg_re] at h'
  exact CharZero.eq_neg_self_iff.mp h'

end SOLieAlgebra
