/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import PhyslibFrontier.QuantumMechanics.CARSystem.Basic
/-!

# Majorana monomials

## i. Overview

For orthonormal labels `e_i`, the fields `γ_i = B(e_i)` of a system of canonical anticommutation
relations (CAR) are Majorana operators. We call each index `i` a Majorana mode. Two Majorana modes
make up one fermionic mode. The operators satisfy `γ_i² = 1`, and `γ_i` anticommutes with `γ_j` for
`i ≠ j`. A product `γ_{i_1} ⋯ γ_{i_k}` of such operators is a Majorana monomial.

Every polynomial in the fields `γ_i` is a superposition of Majorana monomials. A Majorana mode that
occurs twice in a monomial can be removed, at the price of a sign.

## ii. Key results

- `CARSystem.majoranaMonomial` : the product of the fields of a list of Majorana modes.
- `CARSystem.apply_mul_majoranaMonomial_mul_apply` : conjugating a monomial by a Majorana
  operator only changes its sign.
- `CARSystem.exists_nodup_majoranaMonomial_eq` : every monomial is a multiple of one without
  repeated Majorana modes.
- `CARSystem.majoranaMonomial_mem_span_one_of_forall_even` : for an even number of Majorana modes, a
  monomial that keeps its sign under conjugation by every Majorana operator is a multiple of 1.
- `CARSystem.toSubmodule_adjoin_eq_span_majoranaMonomial` : every polynomial in the fields is a
  superposition of Majorana monomials.

## iii. Table of contents

- A. Majorana monomials
- B. Polynomials in the fields of the Majorana modes

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1 (the operator built as the product of the fields of an orthonormal basis,
  and its commutation with the fields), https://arxiv.org/pdf/math-ph/0511030#page=15.
  [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

variable {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Ring A] [StarRing A]
  [Algebra ℂ A] (B : CARSystem (innerₗ E) A) (e : ι → E)

/-!

## A. Majorana monomials

-/

/-- The Majorana monomial `γ_{i_1} ⋯ γ_{i_k}` of a list of Majorana modes `i_1, …, i_k`, where
`γ_i = B(e_i)` is the field of the label `e_i`. -/
def majoranaMonomial (w : List ι) : A := (w.map fun i => B (e i)).prod

@[simp]
lemma majoranaMonomial_nil : B.majoranaMonomial e [] = 1 := rfl

@[simp]
lemma majoranaMonomial_cons (i : ι) (w : List ι) :
    B.majoranaMonomial e (i :: w) = B (e i) * B.majoranaMonomial e w := by
  simp [majoranaMonomial]

lemma majoranaMonomial_append (v w : List ι) :
    B.majoranaMonomial e (v ++ w) = B.majoranaMonomial e v * B.majoranaMonomial e w := by
  simp [majoranaMonomial]

variable {e} (he : Orthonormal ℝ e)

include he in
/-- Moving the Majorana operator `γ_j = B(e_j)` of the Majorana mode `j` through a monomial gives
one sign for each factor belonging to another Majorana mode. -/
lemma apply_mul_majoranaMonomial [DecidableEq ι] (j : ι) (w : List ι) :
    B (e j) * B.majoranaMonomial e w =
      (-1 : ℂ) ^ w.countP (· ≠ j) • (B.majoranaMonomial e w * B (e j)) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rcases eq_or_ne i j with rfl | hij
    · rw [majoranaMonomial_cons, List.countP_cons_of_neg (by simp),
        mul_assoc (B (e i)) (B.majoranaMonomial e w), ← mul_smul_comm, ← ih]
    · rw [majoranaMonomial_cons, ← mul_assoc (B (e j)),
        B.apply_mul_apply_eq_neg (x := e j) (y := e i) (by simpa using he.2 hij.symm),
        neg_mul, mul_assoc, ih, List.countP_cons_of_pos (by simpa using hij), mul_smul_comm,
        pow_succ, mul_smul, neg_one_smul, smul_neg, mul_assoc]

include he in
/-- Conjugating a Majorana monomial by a Majorana operator only changes its sign. -/
lemma apply_mul_majoranaMonomial_mul_apply [DecidableEq ι] (j : ι) (w : List ι) :
    B (e j) * B.majoranaMonomial e w * B (e j) =
      (-1 : ℂ) ^ w.countP (· ≠ j) • B.majoranaMonomial e w := by
  rw [B.apply_mul_majoranaMonomial he, smul_mul_assoc, mul_assoc,
    B.apply_mul_self_of_norm_eq_one (he.1 j), mul_one]

include he in
/-- Every Majorana monomial is a multiple of a monomial without repeated Majorana modes. Each
Majorana mode occurs in both monomials an even number of times, or in both an odd number of
times. -/
lemma exists_nodup_majoranaMonomial_eq [DecidableEq ι] (w : List ι) :
    ∃ (v : List ι) (c : ℂ), v.Nodup ∧ (∀ i, Even (v.count i) ↔ Even (w.count i)) ∧
      B.majoranaMonomial e w = c • B.majoranaMonomial e v := by
  induction w with
  | nil => exact ⟨[], 1, List.nodup_nil, fun _ => Iff.rfl, (one_smul _ _).symm⟩
  | cons j w ih =>
    obtain ⟨v, c, hv, hcount, h⟩ := ih
    by_cases hj : j ∈ v
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hj
      refine ⟨a ++ b, c * (-1) ^ a.countP (· ≠ j),
        hv.sublist ((List.sublist_cons_self j b).append_left a), fun i => ?_, ?_⟩
      · have := hcount i
        simp only [List.count_append, List.count_cons, Nat.even_add] at this ⊢
        tauto
      · rw [majoranaMonomial_cons, h, majoranaMonomial_append, majoranaMonomial_cons,
          majoranaMonomial_append, mul_smul_comm, ← mul_assoc (B (e j)),
          B.apply_mul_majoranaMonomial he, smul_mul_assoc, mul_assoc,
          ← mul_assoc (B (e j)) (B (e j)), B.apply_mul_self_of_norm_eq_one (he.1 j), one_mul,
          smul_smul]
    · refine ⟨j :: v, c, List.nodup_cons.2 ⟨hj, hv⟩, fun i => ?_, ?_⟩
      · simp only [List.count_cons, Nat.even_add, hcount i]
      · rw [majoranaMonomial_cons, majoranaMonomial_cons, h, mul_smul_comm]

include he in
/-- For an even number of Majorana modes, a Majorana monomial that keeps its sign under conjugation
by every Majorana operator is a multiple of the identity. -/
lemma majoranaMonomial_mem_span_one_of_forall_even [DecidableEq ι] [Fintype ι]
    (hι : Even (Fintype.card ι)) {w : List ι} (h : ∀ j, Even (w.countP (· ≠ j))) :
    B.majoranaMonomial e w ∈ Submodule.span ℂ {(1 : A)} := by
  have hparity (j : ι) : Even w.length ↔ Even (w.count j) := by
    have hsplit : w.length = w.count j + w.countP (· ≠ j) := by
      rw [List.length_eq_countP_add_countP (· == j), List.count]
      congr 2
    rw [hsplit, Nat.even_add]
    exact iff_true_right (h j)
  have hlength : Even w.length := by
    by_contra hodd
    have hsum : ∑ j, w.count j = w.length := by
      simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := (w : Multiset ι)) (by simp)
    refine hodd (hsum ▸ ?_)
    rw [Finset.even_sum_iff_even_card_odd,
      Finset.filter_true_of_mem fun j _ => Nat.not_even_iff_odd.1 ((hparity j).not.1 hodd)]
    exact hι
  obtain ⟨v, c, hv, hcount, hw⟩ := B.exists_nodup_majoranaMonomial_eq he w
  have hvnil : v = [] := List.eq_nil_iff_forall_not_mem.2 fun j hj => by
    have := (hcount j).2 ((hparity j).1 hlength)
    rw [List.count_eq_one_of_mem hv hj] at this
    exact Nat.not_even_one this
  rw [hw, hvnil, majoranaMonomial_nil]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)

/-!

## B. Polynomials in the fields of the Majorana modes

-/

/-- Every polynomial in the fields of the Majorana modes is a superposition of Majorana
monomials. -/
lemma toSubmodule_adjoin_eq_span_majoranaMonomial :
    (Algebra.adjoin ℂ (Set.range fun i => B (e i))).toSubmodule =
      Submodule.span ℂ (Set.range (B.majoranaMonomial e)) := by
  rw [Algebra.adjoin_eq_span, ← FreeMonoid.mrange_lift, MonoidHom.coe_mrange]
  congr 1
  ext x
  exact ⟨fun ⟨w, h⟩ => ⟨w.toList, h ▸ (FreeMonoid.lift_apply _ w).symm⟩,
    fun ⟨w, h⟩ => ⟨FreeMonoid.ofList w, h ▸ FreeMonoid.lift_apply _ _⟩⟩

end QuantumMechanics.CARSystem
