/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Pi
/-!

# Functions that vanish outside a finite set and their restrictions

## i. Overview

A function that vanishes outside a finset `T` is determined by its restriction to `T`. The dot
product of such a function with any other function only involves the restrictions to `T`, and an
equation `a = b + x` with `x` vanishing outside `T` splits into a condition outside `T` and one on
`T`.

## ii. Key results

- `Finset.dotProduct_eq_restrict_dotProduct` : the dot product with a function vanishing outside
  a finset is the dot product of the restrictions.
- `Finset.eq_add_iff_restrict_eq_add` : an equation `a = b + x`, with `x` vanishing outside a
  finset, splits into the parts outside and inside the finset.

## iii. Table of contents

- A. Restriction and the dot product
- B. Restriction and addition

## iv. References

* None.

-/

@[expose] public section

namespace Finset

variable {ι : Type*} {T : Finset ι}

/-!

## A. Restriction and the dot product

-/

/-- The dot product of a function vanishing outside a finset with any function equals the dot
product of their restrictions to the finset. -/
lemma dotProduct_eq_restrict_dotProduct {R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    {z : ι → R} (hz : ∀ j ∉ T, z j = 0) (b : ι → R) :
    z ⬝ᵥ b = T.restrict z ⬝ᵥ T.restrict b :=
  ((Finset.sum_coe_sort T fun j => z j * b j).trans
    (Finset.sum_subset (Finset.subset_univ T) fun j _ hj => by simp [hz j hj])).symm

/-!

## B. Restriction and addition

-/

/-- An equation `a = b + x`, with `x` vanishing outside a finset, holds exactly when `a` and `b`
agree outside the finset and the equation holds for the restrictions. -/
lemma eq_add_iff_restrict_eq_add {G : Type*} [AddZeroClass G] {x : ι → G}
    (hx : ∀ j ∉ T, x j = 0) (a b : ι → G) :
    a = b + x ↔ (∀ j ∉ T, a j = b j) ∧ T.restrict a = T.restrict b + T.restrict x := by
  refine ⟨?_, fun ⟨h, hT⟩ => funext fun j => ?_⟩
  · rintro rfl
    exact ⟨fun j hj => by simp [hx j hj], rfl⟩
  · by_cases hj : j ∈ T
    · exact congrFun hT ⟨j, hj⟩
    · simp [h j hj, hx j hj]

end Finset
