/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Complex.Exponential
public import PhyslibFrontier.Mathematics.Groups.U1LieAlgebra.Basic
/-!

# The exponential map of `u(1)` in the hermitian presentation

## i. Overview

In physics a generator of the group `U(1)` of phases is a real number `y`. It gives the phase
`exp(i y)`. This file defines this map from `U1LieAlgebra` to the group `U(1)`. The group is
Mathlib's `unitary ℂ`, the complex numbers of modulus one. The sum of two generators gives the
product of their phases.

An example is the hypercharge factor of the Standard Model gauge group.

## ii. Key results

- `U1LieAlgebra.exp` : the exponential map, sending a generator `y` to the phase `exp(i y)`.
- `U1LieAlgebra.exp_add` : the sum of two generators gives the product of their phases.

## iii. Table of contents

- A. The exponential map

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.3.2 (the group
  `U(1)` as the unit circle in the complex numbers, its Lie algebra as the tangent space at `1`,
  and a phase acting on a representation of given hypercharge),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS2. [ref: baez_guts_notes]

-/

@[expose] public section

namespace U1LieAlgebra

/-!

## A. The exponential map

-/

/-- The exponential map of `u(1)`. It sends the generator `y` to the phase `exp(i y)`. -/
noncomputable def exp (y : U1LieAlgebra) : unitary ℂ :=
  ⟨Complex.exp (Complex.I * toReal y), by
    simp [Unitary.mem_iff, ← Complex.exp_conj, ← Complex.exp_add]⟩

/-- The generator `y` gives the phase `exp(i y)`. -/
@[simp]
lemma coe_exp (y : U1LieAlgebra) : (exp y : ℂ) = Complex.exp (Complex.I * toReal y) := rfl

/-- The zero generator gives the phase `1`. -/
@[simp]
lemma exp_zero : exp 0 = 1 :=
  Subtype.ext (by simp)

/-- The sum of two generators `y` and `z` gives the product of their phases. -/
lemma exp_add (y z : U1LieAlgebra) : exp (y + z) = exp y * exp z :=
  Subtype.ext (by simp [mul_add, Complex.exp_add])

end U1LieAlgebra
