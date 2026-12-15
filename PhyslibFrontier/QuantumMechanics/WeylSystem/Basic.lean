/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.BilinearForm.Properties
/-!

# Weyl systems

## i. Overview

The canonical commutation relation `[Q, P] = i` of quantum mechanics has no solution in bounded
operators, which makes position and momentum awkward to handle directly. Weyl's remedy is to work
with the unitary operators `W(q, p) = e^{i(q·Q + p·P)}` instead. These are bounded, and the
commutation relations turn into the Weyl relations
`W(x) W(y) = e^{-iΠ(x, y)/2} W(x + y)` (Hall, Section 14.2).

Here `x` and `y` run over a real vector space `V`, the classical phase space (or, in field theory,
the space of test functions), and `Π` is an antisymmetric bilinear form on it, the symplectic form.
In this file we write it as `ω`, since `Π` is reserved in Lean.
A Weyl system is a map `W` from `V` into an algebra with an adjoint operation `*`, such as a
C*-algebra, satisfying
- `W(0) = 1`,
- `W(x)* = W(-x)`,
- `W(x) W(y) = e^{-iΠ(x, y)/2} W(x + y)`.

When the algebra is that of the bounded operators on a Hilbert space, a Weyl system is a Hilbert
space representation of the Weyl relations, such as the Schrödinger representation on `L²(ℝⁿ)`.
The properties of Weyl systems used in physics have their own files: generating a C*-algebra
(`IsCCRAlgebra`), regularity (`IsRegular`), irreducibility (`IsIrreducible`), and the generator of
the one-parameter groups `t ↦ W(t x)` (`Generator`).

## ii. Key results

- `WeylSystem` : a Weyl system for a bilinear form `ω` on `V`, valued in a star-algebra.
- `WeylSystem.mem_unitary` : for an antisymmetric form every Weyl operator is unitary.
- `WeylSystem.apply_smul_mul_apply_smul` : the operators `W(t x)` along a line through the origin
  form a one-parameter group.
- `WeylSystem.inner_apply_eq_inner_apply_neg` : on a Hilbert space, `⟨W(y) ψ, φ⟩ = ⟨ψ, W(-y) φ⟩`.

## iii. Table of contents

- A. Weyl systems
- B. Unitarity and one-parameter groups
- C. Weyl systems on a Hilbert space

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations).
  [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

open Complex

/-!

## A. Weyl systems

-/

/-- A Weyl system for the bilinear form `ω` on the phase space `V`, with values in the
algebra `A`: a map `W : V → A` with `W(0) = 1`, `W(x)* = W(-x)` and
`W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`. For physical applications `ω` is the symplectic form
and `A` is a C*-algebra, for example the bounded operators on a Hilbert space. -/
structure WeylSystem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- The Weyl operator `W(x)` of a phase-space vector `x`. -/
  toFun : V → A
  /-- The Weyl operator of the zero vector is the identity. -/
  apply_zero' : toFun 0 = 1
  /-- The adjoint of `W(x)` is `W(-x)`. -/
  star_apply' : ∀ x, star (toFun x) = toFun (-x)
  /-- The Weyl relations `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`. -/
  apply_mul_apply' : ∀ x y, toFun x * toFun y = exp (-(I * ω x y) / 2) • toFun (x + y)

namespace WeylSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

instance : CoeFun (WeylSystem ω A) (fun _ => V → A) := ⟨WeylSystem.toFun⟩

variable (W : WeylSystem ω A)

@[simp]
lemma apply_zero : W 0 = 1 := W.apply_zero'

@[simp]
lemma star_apply (x : V) : star (W x) = W (-x) := W.star_apply' x

lemma apply_mul_apply (x y : V) : W x * W y = exp (-(I * ω x y) / 2) • W (x + y) :=
  W.apply_mul_apply' x y

/-!

## B. Unitarity and one-parameter groups

-/

/-- For an antisymmetric form `ω`, the Weyl operators of two parallel vectors multiply without a
phase. -/
lemma apply_smul_mul_apply_smul (hω : ω.IsAlt) (x : V) (s t : ℝ) :
    W (s • x) * W (t • x) = W ((s + t) • x) := by
  rw [apply_mul_apply, add_smul]
  simp [hω x]

/-- For an antisymmetric form `ω`, every Weyl operator `W(x)` is unitary, with inverse `W(-x)`. -/
lemma mem_unitary (hω : ω.IsAlt) (x : V) : W x ∈ unitary A := by
  rw [Unitary.mem_iff, star_apply]
  constructor
  · simpa using W.apply_smul_mul_apply_smul hω x (-1) 1
  · simpa using W.apply_smul_mul_apply_smul hω x 1 (-1)

/-!

## C. Weyl systems on a Hilbert space

-/

/-- On a Hilbert space, a Weyl operator moves across the inner product as
`⟨W(y) ψ, φ⟩ = ⟨ψ, W(-y) φ⟩`, since its adjoint is `W(-y)`. -/
lemma inner_apply_eq_inner_apply_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeylSystem ω (H →L[ℂ] H)) (y : V) (ψ φ : H) :
    inner ℂ (W y ψ) φ = inner ℂ ψ (W (-y) φ) := by
  rw [← star_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

end WeylSystem

end QuantumMechanics
