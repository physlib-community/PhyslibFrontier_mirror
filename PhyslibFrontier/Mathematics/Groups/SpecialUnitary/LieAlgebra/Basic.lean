/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# The Lie algebra `su(n)` is finite-dimensional

## i. Overview

In the hermitian presentation `SULieAlgebra n ℂ`, a generator of `su(n)` is a traceless hermitian
`n × n` matrix. These matrices form a real vector space of dimension `n² - 1`. So `su(n)` has
finitely many independent generators `T^a`, with `a = 1, …, n² - 1`.

Lean can find that `su(n)` is finite-dimensional from Mathlib's results on subspaces of matrices,
but the search is long. The instances here record its result once. This keeps the search short for
direct sums of several `su(n)`, such as `su(4) ⊕ su(2) ⊕ su(2)`.

## ii. Key results

- `SULieAlgebra.instModuleFree` : `su(n)` has a basis.
- `SULieAlgebra.instModuleFinite` : `su(n)` is finite-dimensional.

## iii. Table of contents

- A. Finite dimensionality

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

end SULieAlgebra
