/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Variable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
/-!

# Two-particle scattering channels

## i. Overview

We model a channel by momentum-labelled one-particle kets and bras. Pairs live in
an ordered algebraic tensor product. This lets us study the algebra of additive
symmetries without assuming that sharp momentum states are normalizable.
The scattering map may represent just the two-to-two block and need not be unitary.
When Hermiticity of the symmetry generators matters, the one-particle states carry an inner
product, as for momenta quantized in a box, where sharp momentum states are normalizable.

## ii. Key results

- `PairChannel.matrixElement` : scattering between product states.
- `InnerProductOneParticleSpace` : one-particle states with an inner product.

## iii. Table of contents

- A. External states and matrix elements

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

/-!

## A. External states and matrix elements

-/

/-- A complex one-particle state space without an inner product or completeness assumption. -/
@[variable_alias]
structure AlgebraicOneParticleSpace (H : Type*) [AddCommGroup H] [Module ℂ H]

/-- A complex one-particle state space with an inner product, without a completeness assumption.
Its sharp momentum states are normalizable, as for momenta quantized in a box. -/
@[variable_alias]
structure InnerProductOneParticleSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One-particle external states for an ordered two-particle scattering channel.
The momentum labels `V` need not index a basis of the state space `H`.
The outgoing bras are linear functionals, not necessarily adjoints of the kets. -/
structure PairChannel (V H : Type*) [AddCommGroup H] [Module ℂ H] where
  /-- Incoming state at a given momentum. -/
  ket : V → H
  /-- Outgoing state in the dual space at a given momentum. -/
  bra : V → Module.Dual ℂ H

namespace PairChannel

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {V : Type*} (C : PairChannel V H)

/-- The incoming product state with the specified momenta. -/
def incoming (p r : V) : H ⊗[ℂ] H := C.ket p ⊗ₜ[ℂ] C.ket r

/-- The outgoing product bra with the specified physical momenta. -/
def outgoing (s t : V) : Module.Dual ℂ (H ⊗[ℂ] H) :=
  TensorProduct.dualDistrib ℂ H H (C.bra s ⊗ₜ[ℂ] C.bra t)

/-- The outgoing bra evaluates a product state as the product of one-particle overlaps. -/
lemma outgoing_tmul (s t : V) (u v : H) :
    C.outgoing s t (u ⊗ₜ[ℂ] v) = C.bra s u * C.bra t v :=
  TensorProduct.dualDistrib_apply _ _ _ _

variable (S : Module.End ℂ (H ⊗[ℂ] H))

/-- The matrix element of a pair operator `S` without imposing momentum conservation. -/
def matrixElement (p r s t : V) : ℂ := C.outgoing s t (S (C.incoming p r))

end PairChannel
