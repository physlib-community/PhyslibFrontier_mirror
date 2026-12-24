/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
/-!

# Irreducibility of equivalent representations

## i. Overview

Two representations `ρ` and `σ` of a monoid are equivalent when a linear isomorphism of their
spaces commutes with the actions. Such an isomorphism maps subrepresentations of `ρ` to those of
`σ`, keeping their inclusions. So `ρ` is irreducible exactly when `σ` is.

## ii. Key results

- `Representation.Equiv.isIrreducible_iff` : equivalent representations are irreducible together.

## iii. Table of contents

- A. Irreducibility of equivalent representations

## iv. References

* Wikipedia, Irreducible representation, section Overview, subsection Reducible and irreducible
  representations, the definition of irreducibility.
  <https://en.wikipedia.org/wiki/Irreducible_representation#Reducible_and_irreducible_representations>.
  [ref: wikipedia_irreducible_representation]
* Wikipedia, Irreducible representation, section Overview, subsection Decomposable and
  indecomposable representations, equivalent representations.
  <https://en.wikipedia.org/wiki/Irreducible_representation#Decomposable_and_indecomposable_representations>.
  [ref: wikipedia_irreducible_representation]

-/

@[expose] public section

namespace Representation

/-!

## A. Irreducibility of equivalent representations

-/

variable {G k V W : Type*} [Monoid G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- Equivalent representations are irreducible together. -/
lemma Equiv.isIrreducible_iff (φ : ρ.Equiv σ) : IsIrreducible ρ ↔ IsIrreducible σ := by
  rw [irreducible_iff_isSimpleModule_asModule, irreducible_iff_isSimpleModule_asModule]
  let e : ρ.asModule ≃ₗ[MonoidAlgebra k G] σ.asModule := LinearEquiv.ofLinearMap
    (IntertwiningMap.equivLinearMapAsModule ρ σ φ.toIntertwiningMap)
    (IntertwiningMap.equivLinearMapAsModule σ ρ φ.symm.toIntertwiningMap)
    (LinearMap.ext fun v => φ.apply_symm_apply v) (LinearMap.ext fun v => φ.symm_apply_apply v)
  exact ⟨fun _ => IsSimpleModule.congr e.symm, fun _ => IsSimpleModule.congr e⟩

end Representation
