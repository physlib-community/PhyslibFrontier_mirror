/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Order.SymmDiff
/-!

# Noncommutative products of commuting involutions

## i. Overview

In a monoid, a noncommutative product over a finite set of pairwise commuting elements that each
square to `1` also squares to `1`. The product of two such products over finite sets `s` and `t`
equals the product over their symmetric difference `symmDiff s t`.

## ii. Key results

- `Finset.noncommProd_mul_self_eq_one` : a product of pairwise commuting elements squaring to `1`
  squares to `1`.
- `Finset.noncommProd_mul_noncommProd_eq_noncommProd_symmDiff` : the product of two products of
  pairwise commuting involutions equals the product over their symmetric difference.

## iii. Table of contents

- A. Products of commuting involutions

## iv. References

* None.

-/

@[expose] public section

namespace Finset

variable {κ M : Type*} [Monoid M]

/-!

## A. Products of commuting involutions

-/

/-- A noncommutative product over a finite set of pairwise commuting elements that each square to
`1` squares to `1`. -/
lemma noncommProd_mul_self_eq_one (s : Finset κ) (f : κ → M)
    (comm : (s : Set κ).Pairwise (Function.onFun Commute f)) (hsq : ∀ k ∈ s, f k * f k = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 := by
  rw [← s.noncommProd_mul_distrib f f comm comm comm,
    s.noncommProd_eq_pow_card (f * f) _ 1 hsq, one_pow]

/-- The product of two noncommutative products of pairwise commuting elements squaring to `1`
equals the product over their symmetric difference. -/
lemma noncommProd_mul_noncommProd_eq_noncommProd_symmDiff [DecidableEq κ] (s t : Finset κ)
    (f : κ → M) (hcomm : ∀ j k, Commute (f j) (f k)) (hsq : ∀ k, f k * f k = 1) :
    s.noncommProd f (by intro a _ b _ _; exact hcomm a b) *
        t.noncommProd f (by intro a _ b _ _; exact hcomm a b) =
      (symmDiff s t).noncommProd f (by intro a _ b _ _; exact hcomm a b) := by
  have hc (u : Finset κ) : (u : Set κ).Pairwise (Function.onFun Commute f) :=
    fun a _ b _ _ => hcomm a b
  have hunion {u v : Finset κ} (h : Disjoint u v) :
      (u ∪ v).noncommProd f (hc _) = u.noncommProd f (hc u) * v.noncommProd f (hc v) :=
    noncommProd_union_of_disjoint h f _
  have hs : s.noncommProd f (hc s) =
      (s \ t).noncommProd f (hc _) * (s ∩ t).noncommProd f (hc _) := by
    rw [← hunion (disjoint_sdiff_inter s t)]
    exact noncommProd_congr (sdiff_union_inter s t).symm (fun _ _ => rfl) _
  have ht : t.noncommProd f (hc t) =
      (s ∩ t).noncommProd f (hc _) * (t \ s).noncommProd f (hc _) := by
    rw [inter_comm, ← hunion (disjoint_sdiff_inter t s).symm]
    exact noncommProd_congr (by rw [union_comm, sdiff_union_inter]) (fun _ _ => rfl) _
  rw [hs, ht, mul_assoc, ← mul_assoc ((s ∩ t).noncommProd f (hc _)),
    noncommProd_mul_self_eq_one _ _ _ (fun k _ => hsq k), one_mul]
  exact (hunion disjoint_sdiff_sdiff).symm

end Finset
