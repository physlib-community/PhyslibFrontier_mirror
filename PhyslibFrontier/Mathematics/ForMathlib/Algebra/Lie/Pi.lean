/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
/-!

# Products of families of Lie algebras

## i. Overview

The product `∀ i, L i` of a family of Lie algebras is a Lie algebra, with the bracket taken in each
factor separately. It is the direct sum of the family when there are finitely many factors. Mathlib
has the product of two Lie algebras, but not of a family.

## ii. Key results

- `Pi.instLieRing`, `Pi.instLieAlgebra` : the product of a family of Lie algebras.
- `Pi.evalLieHom` : the projection onto one factor.
- `Pi.constLieHom` : the diagonal map, taking an element to the same element in every factor.
- `Pi.subsingleton_of_surjective_constLieHom` : the diagonal map into copies of a nontrivial Lie
  algebra is onto only if there is at most one copy.

## iii. Table of contents

- A. The Lie algebra structure on a product
- B. Projections and the diagonal map

## iv. References

* Wikipedia contributors, Lie algebra, section Product and semidirect product (the product of
  Lie algebras has the bracket taken in each factor).
  <https://en.wikipedia.org/wiki/Lie_algebra#Product_and_semidirect_product>.
  [ref: wikipedia_lie_algebra]

-/

@[expose] public section

namespace Pi

variable {R ι : Type*} {L : ι → Type*} [CommRing R] [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra R (L i)]

/-!

## A. The Lie algebra structure on a product

-/

/-- The product of a family of Lie rings, with the bracket taken in each factor separately. -/
instance instLieRing : LieRing (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie _ _ _ := funext fun _ => add_lie _ _ _
  lie_add _ _ _ := funext fun _ => lie_add _ _ _
  lie_self _ := funext fun _ => lie_self _
  leibniz_lie _ _ _ := funext fun _ => leibniz_lie _ _ _

/-- The bracket in a product of Lie algebras is taken in each factor separately. -/
@[simp]
lemma lie_apply (x y : ∀ i, L i) (i : ι) : ⁅x, y⁆ i = ⁅x i, y i⁆ := rfl

/-- The product of a family of Lie algebras. -/
instance instLieAlgebra : LieAlgebra R (∀ i, L i) where
  lie_smul _ _ _ := funext fun _ => lie_smul _ _ _

/-!

## B. Projections and the diagonal map

-/

variable (R) in
/-- The projection of a product of Lie algebras onto the factor `i`. -/
def evalLieHom (i : ι) : (∀ i, L i) →ₗ⁅R⁆ L i where
  __ := LinearMap.proj (R := R) (φ := L) i
  map_lie' := rfl

variable (R ι) in
/-- The diagonal map of a Lie algebra `M` into the product of copies of `M`, taking an element to
  the same element in every factor. -/
def constLieHom (M : Type*) [LieRing M] [LieAlgebra R M] : M →ₗ⁅R⁆ (ι → M) where
  __ := LinearMap.pi fun _ : ι => LinearMap.id (R := R) (M := M)
  map_lie' := rfl

/-- The diagonal map into a product of copies of a nontrivial Lie algebra is onto only if there is
  at most one copy. -/
lemma subsingleton_of_surjective_constLieHom {M : Type*} [LieRing M] [LieAlgebra R M]
    [Nontrivial M] (h : Function.Surjective (constLieHom R ι M)) : Subsingleton ι := by
  refine ⟨fun _ _ => (Function.surjective_comp_right_iff_injective (γ := M)
    (f := fun _ : ι => ())).mp (fun y => ?_) rfl⟩
  obtain ⟨a, ha⟩ := h y
  exact ⟨fun _ => a, ha⟩

end Pi
