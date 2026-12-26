/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.ModelTheory.Basic
public import Mathlib.Algebra.Group.Defs
/-!

# The automorphism group of a first-order structure

## i. Overview

An automorphism of a first-order structure `M` in a language `L` is an isomorphism
`M ≃[L] M` from the structure to itself. Mathlib gives the identity `Language.Equiv.refl`, the
inverse `Language.Equiv.symm` and the composition `Language.Equiv.comp`. In this module we put
these together into a group, as Mathlib does for the automorphisms of other algebraic
structures, for example `MulAut`. The product is composition, the identity is the identity map and
the inverse is the inverse map.

## ii. Key results

- `FirstOrder.Language.Equiv.instGroup` : the automorphisms of a structure form a group under
  composition.
- `FirstOrder.Language.Equiv.mul_apply` : the product of two automorphisms applies the second
  first.

## iii. Table of contents

- A. The group of automorphisms

## iv. References

* Wikipedia contributors, Automorphism group, the introduction. The automorphisms of an object
  form a group under composition. <https://en.wikipedia.org/wiki/Automorphism_group>.
  [ref: wikipedia_automorphism_group]

-/

@[expose] public section

namespace FirstOrder.Language.Equiv

variable {L : Language} {M : Type*} [L.Structure M]

/-!

## A. The group of automorphisms

-/

/-- The automorphisms of a first-order structure form a group. The product is composition, the
identity is `Language.Equiv.refl` and the inverse is `Language.Equiv.symm`. -/
instance instGroup : Group (M ≃[L] M) where
  mul f g := f.comp g
  mul_assoc f g h := (comp_assoc h g f).symm
  one := refl L M
  one_mul := refl_comp
  mul_one := comp_refl
  inv := symm
  inv_mul_cancel := symm_comp_self

lemma mul_def (f g : M ≃[L] M) : f * g = f.comp g := rfl

lemma one_def : (1 : M ≃[L] M) = refl L M := rfl

lemma inv_def (f : M ≃[L] M) : f⁻¹ = f.symm := rfl

/-- The product of two automorphisms applies the second first. -/
@[simp]
lemma mul_apply (f g : M ≃[L] M) (x : M) : (f * g) x = f (g x) := rfl

@[simp]
lemma one_apply (x : M) : (1 : M ≃[L] M) x = x := refl_apply x

@[simp]
lemma inv_apply_self (f : M ≃[L] M) (x : M) : f⁻¹ (f x) = x := f.symm_apply_apply x

@[simp]
lemma apply_inv_self (f : M ≃[L] M) (x : M) : f (f⁻¹ x) = x := f.apply_symm_apply x

end FirstOrder.Language.Equiv
