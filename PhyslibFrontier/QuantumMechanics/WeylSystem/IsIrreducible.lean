/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!

# Irreducible Weyl systems

## i. Overview

A Weyl system on a Hilbert space is irreducible if the Hilbert space cannot be split into smaller
pieces, each mapped into itself by all Weyl operators: the only closed subspaces invariant under
every `W(x)` are `0` and the whole space. Physically, the Weyl operators then act on a single
elementary system rather than on several copies of one. For example, the Schrödinger
representation of one spinless particle on `L²(ℝⁿ)` is expected to be irreducible (not yet proved
here). For a particle with spin, on `L²(ℝⁿ) ⊗ ℂ²`, the Weyl operators do not act on the spin, so
each spin component spans an invariant subspace.

By the Stone–von Neumann theorem, not yet proved here, every regular irreducible Weyl system of a
finite-dimensional symplectic phase space is unitarily equivalent to the Schrödinger
representation. Stone announced the theorem in 1930 and von Neumann published its proof in 1931;
Hall, Theorem 14.8, gives a modern statement.

## ii. Key results

- `WeylSystem.IsIrreducible` : the condition that the Hilbert space is nonzero and has no closed
  subspace, other than `0` and itself, that every `W(x)` maps into itself.

## iii. Table of contents

- A. Irreducibility

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem).
  [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, announcement of the theorem,
  https://doi.org/10.1073/pnas.16.2.172 [ref: stone_1930]
* J. von Neumann, Die Eindeutigkeit der Schrödingerschen Operatoren, Math. Ann. 104 (1931),
  570–578, proof of the theorem,
  https://doi.org/10.1007/BF01457956 [ref: vonneumann_1931]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Irreducibility

-/

/-- A Weyl system on a Hilbert space is irreducible if the Hilbert space is not zero and the only
closed subspaces that every Weyl operator maps into themselves are the zero subspace and the
whole space. -/
structure IsIrreducible (W : WeylSystem ω (H →L[ℂ] H)) : Prop where
  /-- The Hilbert space contains a nonzero vector. -/
  nontrivial : Nontrivial H
  /-- A closed subspace invariant under all Weyl operators is `0` or the whole space. -/
  eq_bot_or_eq_top : ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    (∀ (x : V), ∀ ψ ∈ K, W x ψ ∈ K) → K = ⊥ ∨ K = ⊤

end WeylSystem

end QuantumMechanics
