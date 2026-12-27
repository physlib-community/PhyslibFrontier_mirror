/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import PhyslibFrontier.QuantumMechanics.CARSystem.MajoranaMonomial
/-!

# Twirling over the Majorana modes of a fermionic system

## i. Overview

Let `γ_i = B(e_i)` be the Majorana operators of the orthonormal labels `e_i` in a system of
canonical anticommutation relations (CAR). Each index `i` is a Majorana mode. The twirl over a
Majorana mode adds to an observable `x` its conjugate `γ_i x γ_i`. Twirling over all Majorana modes
one after the other sums the conjugates of `x` by all products of Majorana operators.

For an even number of Majorana modes, the twirl over all of them turns every polynomial in the
fields into a multiple of the identity. This is the tool that shows, in
`CARSystem.eq_zero_of_map_eq_zero`, that representations of these Majorana modes are faithful.

## ii. Key results

- `CARSystem.modeTwirl` : the twirl over a list of Majorana modes.
- `CARSystem.modeTwirl_mem_span_one` : twirling over an even number of Majorana modes gives a
  multiple of the identity.
- `CARSystem.le_modeTwirl` : twirling a positive observable only adds positive terms.

## iii. Table of contents

- A. The twirl over Majorana modes
- B. The twirl over an even number of Majorana modes
- C. Positivity

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1 (the parity of the number of operators),
  https://arxiv.org/pdf/math-ph/0511030#page=15. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

variable {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Algebraic

variable [Ring A] [StarRing A] [Algebra ℂ A] (B : CARSystem (innerₗ E) A) (e : ι → E)

/-!

## A. The twirl over Majorana modes

-/

/-- The twirl over a list of Majorana modes. For each index `i` of the list in turn it adds to an
observable its conjugate by the Majorana operator `γ_i = B(e_i)`. -/
def modeTwirl (l : List ι) : Module.End ℂ A :=
  (l.map fun i => 1 + LinearMap.mulLeftRight ℂ (B (e i), B (e i))).prod

@[simp]
lemma modeTwirl_nil (x : A) : B.modeTwirl e [] x = x := rfl

@[simp]
lemma modeTwirl_cons (i : ι) (l : List ι) (x : A) :
    B.modeTwirl e (i :: l) x = B.modeTwirl e l x + B (e i) * B.modeTwirl e l x * B (e i) := by
  simp [modeTwirl]

/-- The twirl of an observable that a representation sends to zero is also sent to zero. -/
lemma map_modeTwirl_eq_zero {C F : Type*} [Semiring C] [FunLike F A C] [RingHomClass F A C]
    (π : F) (l : List ι) {x : A} (hx : π x = 0) : π (B.modeTwirl e l x) = 0 := by
  induction l with
  | nil => exact hx
  | cons i l ih => simp [ih]

/-!

## B. The twirl over an even number of Majorana modes

-/

variable {e} (he : Orthonormal ℝ e)

include he in
/-- Twirling a Majorana monomial multiplies it by a factor `1 ± 1` for each Majorana mode. -/
lemma modeTwirl_majoranaMonomial [DecidableEq ι] (l w : List ι) :
    B.modeTwirl e l (B.majoranaMonomial e w) =
      (l.map fun j => 1 + (-1 : ℂ) ^ w.countP (· ≠ j)).prod • B.majoranaMonomial e w := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [modeTwirl_cons, ih, mul_smul_comm, smul_mul_assoc,
      B.apply_mul_majoranaMonomial_mul_apply he, List.map_cons, List.prod_cons, add_mul, one_mul,
      add_smul, mul_comm, mul_smul]

include he in
/-- Twirling over an even number of Majorana modes turns every polynomial in their fields into a
multiple of the identity. -/
lemma modeTwirl_mem_span_one [Fintype ι] (hι : Even (Fintype.card ι)) {l : List ι}
    (hl : ∀ i, i ∈ l) {x : A} (hx : x ∈ Algebra.adjoin ℂ (Set.range fun i => B (e i))) :
    B.modeTwirl e l x ∈ Submodule.span ℂ {(1 : A)} := by
  classical
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_eq_span_majoranaMonomial] at hx
  refine (Submodule.span_le (p := (Submodule.span ℂ {(1 : A)}).comap (B.modeTwirl e l))).2 ?_ hx
  rintro _ ⟨w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, B.modeTwirl_majoranaMonomial he]
  by_cases h : ∀ j, Even (w.countP (· ≠ j))
  · exact Submodule.smul_mem _ _ (B.majoranaMonomial_mem_span_one_of_forall_even he hι h)
  · obtain ⟨j, hj⟩ := not_forall.1 h
    have hzero : (l.map fun j => 1 + (-1 : ℂ) ^ w.countP (· ≠ j)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2
        ⟨j, hl j, by rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow, add_neg_cancel]⟩)
    rw [hzero, zero_smul]
    exact zero_mem _

end Algebraic

/-!

## C. Positivity

-/

variable [CStarAlgebra A] (B : CARSystem (innerₗ E) A) (e : ι → E)

/-- For a positive observable, twirling only adds positive terms. -/
lemma le_modeTwirl [PartialOrder A] [StarOrderedRing A] (l : List ι) {x : A} (hx : 0 ≤ x) :
    x ≤ B.modeTwirl e l x := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have h := star_left_conjugate_nonneg (hx.trans ih) (B (e i))
    rw [B.star_apply] at h
    rw [modeTwirl_cons]
    exact ih.trans (le_add_of_nonneg_right h)

end QuantumMechanics.CARSystem
