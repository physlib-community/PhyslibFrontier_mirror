/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# Basic properties of the Lie algebra `su(n)`

## i. Overview

In the hermitian presentation `SULieAlgebra n ℂ`, a generator of `su(n)` is a traceless hermitian
`n × n` matrix. These matrices form a real vector space of dimension `n² - 1`. So `su(n)` has
finitely many independent generators `T^a`, with `a = 1, …, n² - 1`.

Lean can find that `su(n)` is finite-dimensional from Mathlib's results on subspaces of matrices,
but the search is long. The instances here record its result once. This keeps the search short for
direct sums of several `su(n)`, such as `su(4) ⊕ su(2) ⊕ su(2)`.

For `n ≥ 2` the dimension `n² - 1` is positive, so `su(n)` has a nonzero generator. An instance
records this for every numeral `n ≥ 2`, such as `su(2)` and `su(4)`.

A generator is traceless, so its diagonal entries sum to zero. We write this out for `su(2)` and
`su(3)`.

With complex coefficients, the generators of `su(n)` give all traceless matrices. Together with the
identity they give all `n × n` matrices.

## ii. Key results

- `SULieAlgebra.instModuleFree` : `su(n)` has a basis.
- `SULieAlgebra.instModuleFinite` : `su(n)` is finite-dimensional.
- `SULieAlgebra.instNontrivial` : for `n ≥ 2`, `su(n)` has a nonzero generator.
- `SULieAlgebra.val_zero_zero_add_val_one_one_eq_zero` : the two diagonal entries of a generator of
  `su(2)` sum to zero.
- `SULieAlgebra.val_zero_zero_add_val_one_one_add_val_two_two_eq_zero` : the three diagonal entries
  of a generator of `su(3)` sum to zero.
- `SULieAlgebra.submodule_eq_top_of_one_mem_of_val_mem` : a complex space of `n × n` matrices that
  contains the identity and the generators of `su(n)` contains every matrix.

## iii. Table of contents

- A. Finite dimensionality
- B. Nontriviality
- C. The diagonal entries of a generator
- D. Complex combinations of the generators

## iv. References

* Wikipedia contributors, Special unitary group, section Lie algebra (the Lie algebra `su(n)` has
  dimension `n² - 1`). <https://en.wikipedia.org/wiki/Special_unitary_group#Lie_algebra>.
  [ref: wikipedia_special_unitary_group]

-/

@[expose] public section

namespace SULieAlgebra

variable {n : ℕ}

/-!

## A. Finite dimensionality

-/

/-- The Lie algebra `su(n)` has a basis, as every real vector space does. -/
instance instModuleFree : Module.Free ℝ (SULieAlgebra n ℂ) := inferInstance

/-- The Lie algebra `su(n)` is finite-dimensional. -/
instance instModuleFinite : Module.Finite ℝ (SULieAlgebra n ℂ) := inferInstance

/-!

## B. Nontriviality

-/

/-- For `n ≥ 2` the Lie algebra `su(n)` has a nonzero generator, since its dimension `n² - 1` is
  positive. -/
instance instNontrivial [n.AtLeastTwo] : Nontrivial (SULieAlgebra n ℂ) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [SULieAlgebra.finrank_eq]
    have := Nat.AtLeastTwo.one_lt (n := n)
    have : 1 < n ^ 2 := Nat.one_lt_pow two_ne_zero this
    omega)

/-!

## C. The diagonal entries of a generator

-/

variable {R : Type*} [CommRing R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

/-- The two diagonal entries of a generator of `su(2)` sum to zero. -/
lemma val_zero_zero_add_val_one_one_eq_zero (x : SULieAlgebra 2 R) : x.1 0 0 + x.1 1 1 = 0 :=
  (Matrix.trace_fin_two x.1).symm.trans x.trace_val_eq_zero

/-- The three diagonal entries of a generator of `su(3)` sum to zero. -/
lemma val_zero_zero_add_val_one_one_add_val_two_two_eq_zero (x : SULieAlgebra 3 R) :
    x.1 0 0 + x.1 1 1 + x.1 2 2 = 0 :=
  (Matrix.trace_fin_three x.1).symm.trans x.trace_val_eq_zero

/-!

## D. Complex combinations of the generators

-/

/-- A complex vector space of `n × n` matrices that contains the identity and every generator of
  `su(n)` contains all `n × n` matrices. -/
lemma submodule_eq_top_of_one_mem_of_val_mem [NeZero n]
    {W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (hone : 1 ∈ W)
    (hval : ∀ x : SULieAlgebra n ℂ, x.1 ∈ W) : W = ⊤ := by
  have hA (A : Complexification n) : toMatrixℂ A ∈ W := by
    induction A using TensorProduct.inductionOn with
    | tmul z x => exact W.smul_mem z (hval x)
    | add A B hA hB => rw [map_add]; exact W.add_mem hA hB
  refine (Submodule.eq_top_iff' (p := W)).mpr fun M => ?_
  have hM : (M - (M.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
    simp [Matrix.trace_sub, Matrix.trace_smul, NeZero.ne]
  rw [← sub_add_cancel M ((M.trace / n) • 1), ← toMatrixℂ_ofTracelessℂ _ hM]
  exact W.add_mem (hA _) (W.smul_mem _ hone)

end SULieAlgebra
