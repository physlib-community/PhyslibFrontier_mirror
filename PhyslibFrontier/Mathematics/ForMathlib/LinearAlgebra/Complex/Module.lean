/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Real and imaginary parts in complex ⋆-modules

## i. Overview

Every element of a complex ⋆-module is the sum of its real part and the imaginary unit times its
imaginary part, both of which are self-adjoint. Hence an additive function that multiplies by a
fixed constant under multiplication by the imaginary unit is determined by its values on
self-adjoint elements.

## ii. Key results

- `ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul` : two such functions that agree on
  self-adjoint elements agree everywhere.

## iii. Table of contents

- A. Functions determined by their values on self-adjoint elements

## iv. References

* Wikipedia, Self-adjoint operator, section Bounded self-adjoint operators (every bounded operator
  is `A + iB` with `A` and `B` self-adjoint).
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Bounded_self-adjoint_operators>.
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public section

open ComplexStarModule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-! ## A. Functions determined by their values on self-adjoint elements -/

/-- Two additive complex-valued functions on a complex ⋆-module that turn multiplication by the
imaginary unit into multiplication by the same constant, and agree on self-adjoint elements, agree
everywhere. -/
lemma ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul {f g : A → ℂ} {c : ℂ}
    (hf_add : ∀ a b, f (a + b) = f a + f b) (hg_add : ∀ a b, g (a + b) = g a + g b)
    (hf : ∀ a, f (Complex.I • a) = c * f a) (hg : ∀ a, g (Complex.I • a) = c * g a)
    (h : ∀ a : A, IsSelfAdjoint a → f a = g a) (a : A) : f a = g a := by
  rw [← realPart_add_I_smul_imaginaryPart a, hf_add, hg_add, hf, hg, h _ (realPart a).2,
    h _ (imaginaryPart a).2]
