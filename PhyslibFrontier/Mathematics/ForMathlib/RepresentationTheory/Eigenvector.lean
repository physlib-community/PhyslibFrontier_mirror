/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.Complex.Circle
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.InnerProductSpace.LinearMap
/-!

# Common eigenvectors in norm-preserving representations

## i. Overview

Let `ρ` be a representation of a monoid on a complex normed space by norm-preserving maps.
Suppose a nonzero vector `x` is an eigenvector of every `ρ g`. Then its eigenvalues have
modulus one, and together they form a homomorphism from the monoid to the unit circle.

## ii. Key results

- `Representation.exists_monoidHom_circle_forall_apply_eq_smul` : the eigenvalues of a common
  eigenvector form a homomorphism to the unit circle.

## iii. Table of contents

- A. Eigenvalues of a common eigenvector

## iv. References

* Wikipedia, Unitary matrix, section Properties.
  <https://en.wikipedia.org/wiki/Unitary_matrix#Properties>. [ref: wikipedia_unitary_matrix]

-/

@[expose] public section

namespace Representation

variable {G V : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-!

## A. Eigenvalues of a common eigenvector

-/

/-- The eigenvalues of a common eigenvector of a norm-preserving complex representation of a
monoid form a homomorphism from the monoid to the unit circle. -/
lemma exists_monoidHom_circle_forall_apply_eq_smul (ρ : Representation ℂ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {x : V} (hx : x ≠ 0) (h : ∀ g, ∃ a : ℂ, ρ g x = a • x) :
    ∃ χ : G →* Circle, ∀ g, ρ g x = (χ g : ℂ) • x := by
  choose a ha using h
  have hinj := smul_left_injective ℂ hx
  have h1 : a 1 = 1 := hinj (by
    simp only [← ha, map_one, one_apply_eq_self, one_smul])
  have hmul (g g' : G) : a (g * g') = a g * a g' := hinj (by
    simp only
    rw [← ha, map_mul, mul_apply_eq_comp, ha, map_smul, ha, smul_smul, mul_comm])
  have hnorm (g : G) : ‖a g‖ = 1 :=
    LinearIsometry.norm_eq_one_of_apply_eq_smul ⟨ρ g, hρ g⟩ (ha g) (norm_ne_zero_iff.2 hx)
  exact ⟨{ toFun := fun g => { val := a g, property := mem_sphere_zero_iff_norm.2 (hnorm g) }
           map_one' := Subtype.ext h1
           map_mul' := fun g g' => Subtype.ext (hmul g g') }, ha⟩

end Representation
