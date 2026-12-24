/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# Diagonal generators of `su(n)`

## i. Overview

In the hermitian presentation `SULieAlgebra n ℂ`, a generator of `su(n)` is a traceless hermitian
matrix. The diagonal generators are the matrices `diag(q 0, …, q (n - 1))` with real entries that
sum to zero. They commute with each other, and they form the Cartan subalgebra of `su(n)`.

## ii. Key results

- `SULieAlgebra.diagonal` : the diagonal generator of `su(n)` with given real entries.
- `SULieAlgebra.diagonal_lie_diagonal` : two diagonal generators commute.

## iii. Table of contents

- A. Diagonal generators

## iv. References

* Wikipedia contributors, Special unitary group, section Lie algebra (the diagonal matrices with
  trace zero as a Cartan subalgebra of `su(n)`).
  <https://en.wikipedia.org/wiki/Special_unitary_group#Lie_algebra>.
  [ref: wikipedia_special_unitary_group]

-/

@[expose] public section

namespace SULieAlgebra

variable {n : ℕ}

/-!

## A. Diagonal generators

-/

/-- The diagonal generator of `su(n)` whose `i`-th diagonal entry is the real number `q i`. The
  entries must sum to zero, so that the matrix is traceless. -/
noncomputable def diagonal (q : Fin n → ℝ) (hq : ∑ i, q i = 0) : SULieAlgebra n ℂ :=
  ofMatrix (Matrix.diagonal fun i => (q i : ℂ))
    (by simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose])
    (by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hq, Complex.ofReal_zero])

/-- The matrix of the diagonal generator with entries `q` is the diagonal matrix of these
  entries. -/
@[simp]
lemma val_diagonal (q : Fin n → ℝ) (hq : ∑ i, q i = 0) :
    (diagonal q hq).1 = Matrix.diagonal fun i => (q i : ℂ) := rfl

/-- Two diagonal generators of `su(n)` commute. -/
@[simp]
lemma diagonal_lie_diagonal (q q' : Fin n → ℝ) (hq : ∑ i, q i = 0) (hq' : ∑ i, q' i = 0) :
    ⁅diagonal q hq, diagonal q' hq'⁆ = 0 :=
  Subtype.ext (by simp [mul_comm])

end SULieAlgebra
