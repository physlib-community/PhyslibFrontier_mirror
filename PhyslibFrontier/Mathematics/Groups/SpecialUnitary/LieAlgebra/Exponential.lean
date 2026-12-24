/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.Exponential
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# The exponential map of `su(n)` in the hermitian presentation

## i. Overview

In physics a generator `T` of `SU(n)` is a traceless hermitian matrix. It gives the group
elements `exp(i θ T)`, where `θ` is a real parameter. This file defines the map `T ↦ exp(i T)`
from `SULieAlgebra n ℂ` to the group `SU(n)`.

Physlib's `Matrix.specialUnitaryGroup.exp` is the exponential of a traceless skew-hermitian
matrix. The map here applies it to the skew-hermitian matrix `i T`.

## ii. Key results

- `SULieAlgebra.exp` : the exponential map `T ↦ exp(i T)` from `su(n)` to `SU(n)`.
- `SULieAlgebra.exp_add_smul` : the elements `exp (θ • T)`, with `θ` real, form a one-parameter
  subgroup.

## iii. Table of contents

- A. The exponential map
- B. One-parameter subgroups

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 15, Section 15.2 (an `SU(2)` transformation written as the exponential of `i` times a
  real combination of the generators `σ^i / 2`). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace SULieAlgebra

open Matrix

variable {n : ℕ}

/-!

## A. The exponential map

-/

/-- The exponential map of `su(n)`. It sends a traceless hermitian matrix `x` to the element
  `exp(i x)` of `SU(n)`. -/
noncomputable def exp (x : SULieAlgebra n ℂ) : specialUnitaryGroup (Fin n) ℂ :=
  Matrix.specialUnitaryGroup.exp ⟨Complex.I • x.1,
    Matrix.specialUnitaryGroup.mem_modelSubmodule_iff.mpr
      ⟨by rw [conjTranspose_smul, ← star_eq_conjTranspose, x.star_val_eq, Complex.star_def,
        Complex.conj_I, neg_smul],
      by rw [trace_smul, x.trace_val_eq_zero, smul_zero]⟩⟩

/-- The matrix of the group element `exp x` is the matrix exponential of `Complex.I • x.1`. Here
  `x.1` is the traceless hermitian matrix of the generator `x`. -/
@[simp]
lemma coe_exp (x : SULieAlgebra n ℂ) : (exp x).1 = NormedSpace.exp (Complex.I • x.1) :=
  Matrix.specialUnitaryGroup.coe_exp _

/-- The zero generator gives the identity of `SU(n)`. -/
@[simp]
lemma exp_zero : exp (0 : SULieAlgebra n ℂ) = 1 :=
  Subtype.ext (by simp)

/-!

## B. One-parameter subgroups

-/

/-- For a generator `x` and real parameters `s` and `t`, the group elements obey
  `exp ((s + t) • x) = exp (s • x) * exp (t • x)`. So the elements `exp (θ • x)`, with `θ` real,
  form a one-parameter subgroup of `SU(n)`. -/
lemma exp_add_smul (s t : ℝ) (x : SULieAlgebra n ℂ) :
    exp ((s + t) • x) = exp (s • x) * exp (t • x) := by
  refine Subtype.ext ?_
  rw [MulMemClass.coe_mul, coe_exp, coe_exp, coe_exp, ← Matrix.exp_add_of_commute]
  · rw [add_smul, Submodule.coe_add, smul_add]
  · exact (((Commute.refl x.1).smul_left s).smul_right t).smul_left Complex.I |>.smul_right
      Complex.I

/-- The generator `-x` gives the inverse of the group element `exp x`. -/
lemma exp_neg (x : SULieAlgebra n ℂ) : exp (-x) = (exp x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := exp_add_smul (-1) 1 x
  rwa [neg_add_cancel, zero_smul ℝ x, exp_zero, neg_one_smul ℝ x, one_smul ℝ x, eq_comm] at h

end SULieAlgebra
