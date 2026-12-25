/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
/-!

# Products and sums over pairs, split by the order of the two entries

## i. Overview

For a linear order on a finite type `α`, a product over all pairs `p : α × α` splits into the
pairs with `p.1 < p.2`, each taken with its exchange `p.swap`, and the diagonal pairs `(i, i)`.

## ii. Key results

- `Fintype.prod_prod_type_eq_prod_subtype_lt_mul_prod_diag` : splitting a product over pairs.
- `Fintype.sum_prod_type_eq_sum_subtype_lt_add_sum_diag` : splitting a sum over pairs.

## iii. Table of contents

- A. Splitting by the order of the entries

## iv. References

* None.

-/

@[expose] public section

namespace Fintype

variable {α M : Type*} [LinearOrder α] [Fintype α]

/-!

## A. Splitting by the order of the entries

-/

/-- A product over all pairs `(i, j)` splits into the pairs with `i < j`, their exchanges, and the
  diagonal pairs `(i, i)`. -/
@[to_additive sum_prod_type_eq_sum_subtype_lt_add_sum_diag /-- A sum over all pairs `(i, j)`
  splits into the pairs with `i < j`, their exchanges, and the diagonal pairs `(i, i)`. -/]
lemma prod_prod_type_eq_prod_subtype_lt_mul_prod_diag [CommMonoid M] (f : α × α → M) :
    ∏ p, f p = (∏ s : {p : α × α // p.1 < p.2}, (f s * f s.1.swap)) * ∏ i, f (i, i) := by
  have hsub (P : α × α → Prop) [DecidablePred P] :
      ∏ s : {p // P p}, f s = ∏ p ∈ Finset.univ.filter P, f p :=
    (Finset.prod_subtype _ (fun p => by simp) f).symm
  have hswap : ∏ s : {p : α × α // p.1 < p.2}, f s.1.swap =
      ∏ s : {p : α × α // ¬p.1 < p.2 ∧ p.2 < p.1}, f s :=
    Fintype.prod_equiv ⟨fun s => ⟨s.1.swap, s.2.asymm, s.2⟩, fun s => ⟨s.1.swap, s.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  have hdiag : ∏ i, f (i, i) = ∏ s : {p : α × α // ¬p.1 < p.2 ∧ ¬p.2 < p.1}, f s :=
    Fintype.prod_equiv ⟨fun i => ⟨(i, i), lt_irrefl i, lt_irrefl i⟩, fun s => s.1.1, fun _ => rfl,
      fun s => Subtype.ext (Prod.ext rfl (le_antisymm (not_lt.1 s.2.2) (not_lt.1 s.2.1)))⟩ _ _
      fun _ => rfl
  rw [Finset.prod_mul_distrib, hswap, hdiag, hsub, hsub, hsub, mul_assoc, ← Finset.filter_filter,
    ← Finset.filter_filter, Finset.prod_filter_mul_prod_filter_not,
    Finset.prod_filter_mul_prod_filter_not]

end Fintype
