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
    (hcomm : ∀ j k, Commute (f j) (f k)) (hsq : ∀ k, f k * f k = 1) :
    s.noncommProd f (by intro a _ b _ _; exact hcomm a b) *
      s.noncommProd f (by intro a _ b _ _; exact hcomm a b) = 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a u ha ih =>
    have hc : Set.Pairwise (u : Set κ) (Function.onFun Commute f) :=
      fun x _ y _ _ => hcomm x y
    rw [Finset.noncommProd_cons]
    have hca : Commute (f a) (u.noncommProd f hc) :=
      Finset.noncommProd_commute _ _ _ _ fun b _ => hcomm a b
    calc f a * u.noncommProd f hc * (f a * u.noncommProd f hc)
        = f a * f a * (u.noncommProd f hc * u.noncommProd f hc) := by
          rw [mul_assoc, ← mul_assoc (u.noncommProd f hc), ← hca.eq, mul_assoc, mul_assoc]
      _ = 1 := by rw [hsq a, ih, mul_one]

/-- The product of two noncommutative products of pairwise commuting elements squaring to `1`
equals the product over their symmetric difference. -/
lemma noncommProd_mul_noncommProd_eq_noncommProd_symmDiff [DecidableEq κ] (s t : Finset κ)
    (f : κ → M)
    (hcomm : ∀ j k, Commute (f j) (f k)) (hsq : ∀ k, f k * f k = 1) :
    s.noncommProd f (by intro a _ b _ _; exact hcomm a b) *
        t.noncommProd f (by intro a _ b _ _; exact hcomm a b) =
      (symmDiff s t).noncommProd f (by intro a _ b _ _; exact hcomm a b) := by
  have hc (u : Finset κ) : Set.Pairwise (u : Set κ) (Function.onFun Commute f) :=
    fun a _ b _ _ => hcomm a b
  have hd1 : Disjoint (s \ t) (s ∩ t) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)
  have hd2 : Disjoint (s ∩ t) (t \ s) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)
  have hd3 : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)
  have h1 : s.noncommProd f (hc s) =
      (s \ t).noncommProd f (hc _) * (s ∩ t).noncommProd f (hc _) := by
    have hs : s = (s \ t) ∪ (s ∩ t) := (Finset.sdiff_union_inter s t).symm
    conv_lhs => rw [hs]
    exact Finset.noncommProd_union_of_disjoint hd1 _ _
  have h2 : t.noncommProd f (hc t) =
      (s ∩ t).noncommProd f (hc _) * (t \ s).noncommProd f (hc _) := by
    have ht : t = (s ∩ t) ∪ (t \ s) := by
      rw [Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
    conv_lhs => rw [ht]
    exact Finset.noncommProd_union_of_disjoint hd2 _ _
  have h3 : (symmDiff s t).noncommProd f (hc _) =
      (s \ t).noncommProd f (hc _) * (t \ s).noncommProd f (hc _) :=
    Finset.noncommProd_union_of_disjoint hd3 _ _
  rw [h1, h2, h3, mul_assoc, ← mul_assoc ((s ∩ t).noncommProd f (hc _)),
    noncommProd_mul_self_eq_one (s ∩ t) f hcomm hsq, one_mul]

end Finset
