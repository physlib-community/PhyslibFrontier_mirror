/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
/-!

# Scalar actions under an equivalence of representations

## i. Overview

Two representations `ρ` and `σ` of a monoid are equivalent when a linear isomorphism of their
spaces commutes with the actions. Suppose that a group element `g` acts on the first space as
multiplication by a scalar `a`, and on the second as multiplication by a scalar `b`. If the spaces
are nonzero, then `a = b`. Indeed the isomorphism maps a nonzero vector `v` to a nonzero vector,
and it maps `a • v` both to `a` and to `b` times that vector. For example, the representations of
the integers on `ℂ` by `k ↦ (-1) ^ k` and by the trivial action are not equivalent.

## ii. Key results

- `Representation.Equiv.eq_of_forall_apply_eq_smul` : a group element acting by scalars on two
  nonzero equivalent representations acts by the same scalar.

## iii. Table of contents

- A. Scalar actions under an equivalence

## iv. References

* Wikipedia, Irreducible representation, section Overview, subsection Decomposable and
  indecomposable representations, equivalent representations.
  <https://en.wikipedia.org/wiki/Irreducible_representation#Decomposable_and_indecomposable_representations>.
  [ref: wikipedia_irreducible_representation]

-/

@[expose] public section

namespace Representation

/-!

## A. Scalar actions under an equivalence

-/

variable {G k V W : Type*} [Monoid G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- If an element `g` acts by the scalar `a` in a nonzero representation `ρ` and by the scalar `b`
in an equivalent representation `σ`, then `a = b`. -/
lemma Equiv.eq_of_forall_apply_eq_smul [Nontrivial V] (φ : ρ.Equiv σ) {g : G} {a b : k}
    (hρ : ∀ v, ρ g v = a • v) (hσ : ∀ w, σ g w = b • w) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hφv : φ v ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff φ (EquivLike.injective φ)]
  have h := IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v
  rw [hρ, hσ, map_smul] at h
  exact smul_left_injective k hφv h

end Representation
