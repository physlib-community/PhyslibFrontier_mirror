/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
/-!

# Lagrange basis polynomials under a field homomorphism

## i. Overview

For an operator with finitely many distinct eigenvalues, the projection onto one eigenvalue is the
Lagrange basis polynomial of that eigenvalue applied to the operator, its Frobenius covariant. When
the eigenvalues of a complex operator are real, this polynomial has real coefficients, so for a
self-adjoint operator the projection is self-adjoint. This is used for the projections onto the
values of an observable. This file proves the underlying fact. Mapping the coefficients of a
Lagrange basis polynomial by a homomorphism of fields gives the Lagrange basis polynomial of the
mapped nodes.

## ii. Key results

- `Lagrange.map_basisDivisor` : mapping a Lagrange basis divisor by a field homomorphism gives
  the basis divisor of the mapped nodes.
- `Lagrange.map_basis` : mapping a Lagrange basis polynomial by a field homomorphism gives the
  basis polynomial of the mapped nodes.

## iii. Table of contents

- A. Lagrange basis polynomials under a field homomorphism

## iv. References

* Wikipedia contributors, Lagrange polynomial, section Barycentric form (the Lagrange basis
  polynomials as products of linear factors in the nodes).
  <https://en.wikipedia.org/wiki/Lagrange_polynomial#Barycentric_form>.
  [ref: wikipedia_lagrange_polynomial]

-/

@[expose] public section

namespace Lagrange

open Polynomial

/-!

## A. Lagrange basis polynomials under a field homomorphism

-/

variable {F K : Type*} [Field F] [Field K] (f : F →+* K)

/-- Mapping the coefficients of the Lagrange basis divisor of two nodes by a field homomorphism
gives the basis divisor of the mapped nodes. -/
lemma map_basisDivisor (x y : F) :
    (basisDivisor x y).map f = basisDivisor (f x) (f y) := by
  simp [basisDivisor]

/-- Mapping the coefficients of a Lagrange basis polynomial by a field homomorphism `f` gives the
Lagrange basis polynomial of the mapped nodes. -/
lemma map_basis {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → F) (i : ι) :
    (Lagrange.basis s v i).map f = Lagrange.basis s (fun j => f (v j)) i := by
  simp only [Lagrange.basis, Polynomial.map_prod, map_basisDivisor]

end Lagrange
