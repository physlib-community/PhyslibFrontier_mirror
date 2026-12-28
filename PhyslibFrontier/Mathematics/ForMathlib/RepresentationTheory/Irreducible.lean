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

A representation `ρ` of `G` composed with a surjective monoid homomorphism `f : H →* G` has the
same invariant subspaces as `ρ`. So the composite is irreducible exactly when `ρ` is.

## ii. Key results

- `Representation.Equiv.isIrreducible_iff` : equivalent representations are irreducible together.
- `Representation.isIrreducible_comp_iff_of_surjective` : composing with a surjective monoid
  homomorphism keeps irreducibility.

## iii. Table of contents

- A. Irreducibility of equivalent representations
- B. Irreducibility after a surjective change of group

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

/-!

## B. Irreducibility after a surjective change of group

-/

/-- Composing a representation with a surjective monoid homomorphism keeps irreducibility, in both
directions. -/
lemma isIrreducible_comp_iff_of_surjective {H : Type*} [Monoid H] (ρ : Representation k G V)
    {f : H →* G} (hf : Function.Surjective f) : IsIrreducible (ρ.comp f) ↔ IsIrreducible ρ := by
  let e : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun W := ⟨W.toSubmodule, fun g v hv => by
        obtain ⟨h, rfl⟩ := hf g
        exact W.apply_mem_toSubmodule h hv⟩
      invFun W := ⟨W.toSubmodule, fun h _ hv => W.apply_mem_toSubmodule (f h) hv⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

end Representation
