/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Filter.AtTopBot.Basic
/-!

# The Poincaré lemma on a two-dimensional grid

## i. Overview

Let two commuting steps move the points of a grid. Let values `a` and `b` sit on the links of the
two directions. Suppose their sums along the two paths around every elementary square agree.
Suppose also that they vanish far along the first direction. Then they are the differences of a
potential. At each point, the potential is minus the sum of `a` along the ray in the first
direction.

## ii. Key results

- `exists_vadd_sub_eq_of_add_eq_add` : existence of the potential.

## iii. Table of contents

- A. The potential

## iv. References

- No references.

-/

@[expose] public section

open Filter

/-! ## A. The potential -/

/-- Values on the links of a two-dimensional grid are differences of a potential if their sums
around every elementary square agree and they vanish far along the first direction. -/
lemma exists_vadd_sub_eq_of_add_eq_add {M X A : Type*} [AddCommMonoid M] [AddAction M X]
    [AddCommGroup A] (u v : M) (a b : X → A)
    (hsquare : ∀ x, a x + b (u +ᵥ x) = b x + a (v +ᵥ x))
    (ha : ∀ x, ∀ᶠ k : ℕ in atTop, a (k • u +ᵥ x) = 0)
    (hb : ∀ x, ∀ᶠ k : ℕ in atTop, b (k • u +ᵥ x) = 0) :
    ∃ f : X → A, (∀ x, f (u +ᵥ x) - f x = a x) ∧ (∀ x, f (v +ᵥ x) - f x = b x) ∧
      ∀ x, (∀ k : ℕ, a (k • u +ᵥ x) = 0) → f x = 0 := by
  refine ⟨fun x => -∑ᶠ k : ℕ, a (k • u +ᵥ x), ?_⟩
  have key (x : X) : (-∑ᶠ k : ℕ, a (k • u +ᵥ (u +ᵥ x))) - (-∑ᶠ k : ℕ, a (k • u +ᵥ x)) = a x ∧
      (-∑ᶠ k : ℕ, a (k • u +ᵥ (v +ᵥ x))) - (-∑ᶠ k : ℕ, a (k • u +ᵥ x)) = b x := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((ha x).and ((ha (v +ᵥ x)).and (hb x)))
    have hsum (y : X) (hy : ∀ k ≥ N, a (k • u +ᵥ y) = 0) :
        ∑ᶠ k : ℕ, a (k • u +ᵥ y) = ∑ k ∈ Finset.range N, a (k • u +ᵥ y) := by
      refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
      rw [Finset.coe_range, Set.mem_Iio]
      exact lt_of_not_ge fun h => hk (hy k h)
    have hshift (k : ℕ) : k • u +ᵥ (u +ᵥ x) = (k + 1) • u +ᵥ x := by
      rw [succ_nsmul, add_vadd]
    have hcomm (k : ℕ) : k • u +ᵥ (v +ᵥ x) = v +ᵥ (k • u +ᵥ x) := by
      rw [← add_vadd, add_comm, add_vadd]
    constructor
    · have hx := hsum x fun k hk => (hN k hk).1
      have hux := hsum (u +ᵥ x) fun k hk => by
        rw [hshift]
        exact (hN (k + 1) (by omega)).1
      have h := Finset.sum_range_sub' (fun k => a (k • u +ᵥ x)) N
      simp only [(hN N le_rfl).1, sub_zero, zero_nsmul, zero_vadd,
        Finset.sum_sub_distrib] at h
      rw [neg_sub_neg, hx, hux]
      simpa only [hshift] using h
    · have hx := hsum x fun k hk => (hN k hk).1
      have hvx := hsum (v +ᵥ x) fun k hk => by
        rw [hcomm]
        simpa only [hcomm] using (hN k hk).2.1
      have h := Finset.sum_range_sub' (fun k => b (k • u +ᵥ x)) N
      simp only [(hN N le_rfl).2.2, sub_zero, zero_nsmul, zero_vadd] at h
      rw [neg_sub_neg, hx, hvx, ← Finset.sum_sub_distrib, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcomm, succ_nsmul', add_vadd, sub_eq_sub_iff_add_eq_add]
      exact hsquare _
  exact ⟨fun x => (key x).1, fun x => (key x).2, fun x hx => by simp [hx]⟩
