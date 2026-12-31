/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRSystem.PositionMomentum
/-!

# Faithfulness of the polynomial canonical commutation relations

## i. Overview

For finitely many canonical pairs, the canonical commutation relations account for all
polynomial identities in position and momentum in any nonzero representation.

We consider one coordinate at a time, either a position or a momentum. We write polynomials
with powers of this coordinate on the left and coefficients in the remaining coordinates.
Commuting with its conjugate differentiates these polynomials up to a factor of `±i`.

## ii. Key results

- `PolynomialCCRAlgebra.injective_algHom` : every unital complex algebra representation of
  the polynomial CCR algebra of standard phase space in a nonzero algebra is faithful.

## iii. Table of contents

- A. Ordering one coordinate
- B. Differentiation by commutators
- C. Faithfulness

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (position and momentum).
  <https://doi.org/10.1007/978-1-4614-7116-5_14>. [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics.PolynomialCCRAlgebra

open Space Complex

variable {n : ℕ}

local notation "R" m:max => PolynomialCCRAlgebra (symplecticForm m)
local notation "A" m:max => ccrSystem (symplecticForm m)

/-!

## A. Ordering one coordinate

-/

variable (X : R n) (S : Subalgebra ℂ (R n))

/-- Polynomials of bounded degree in a chosen canonical coordinate, with coefficients
from the subalgebra `S` on the right. -/
private def Ordered : ℕ → R n → Prop
  | 0, p => p ∈ S
  | k + 1, p => ∃ a ∈ S, ∃ b, Ordered k b ∧ p = a + X * b

private lemma ordered_mono {k l : ℕ} (h : k ≤ l) {p : R n} (hp : Ordered X S k p) :
    Ordered X S l p := by
  induction k generalizing l p with
  | zero =>
    clear h
    induction l generalizing p with
    | zero => exact hp
    | succ l ih => exact ⟨p, hp, 0, ih S.zero_mem, by simp⟩
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hp
      exact ⟨a, ha, b, ih (by omega) hb, rfl⟩

private lemma ordered_add {k : ℕ} {p q : R n} (hp : Ordered X S k p) (hq : Ordered X S k q) :
    Ordered X S k (p + q) := by
  induction k generalizing p q with
  | zero => exact S.add_mem hp hq
  | succ k ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    obtain ⟨c, hc, d, hd, rfl⟩ := hq
    exact ⟨a + c, S.add_mem ha hc, b + d, ih hb hd, by rw [mul_add]; abel⟩

private lemma ordered_mul_left {Y : R n} (hY : Y ∈ S) (h : ∃ c : ℂ, Y * X - X * Y = c • 1)
    {k : ℕ} {p : R n} (hp : Ordered X S k p) : Ordered X S k (Y * p) := by
  induction k generalizing p Y with
  | zero => exact S.mul_mem hY hp
  | succ k ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    obtain ⟨c, hc⟩ := h
    rw [show Y * (a + X * b) = Y * a + X * (Y * b) + (Y * X - X * Y) * b by
      noncomm_ring, hc]
    exact ordered_add X S ⟨_, S.mul_mem hY ha, _, ih hY ⟨c, hc⟩ hb, rfl⟩
      (ordered_mono X S (Nat.le_succ k)
        (ih (S.smul_mem S.one_mem c) ⟨0, by simp⟩ hb))

private lemma exists_ordered {s : Set (R n)} (hs : s ⊆ S)
    (hc : ∀ Y ∈ s, ∃ c : ℂ, Y * X - X * Y = c • 1)
    {p : R n} (hp : p ∈ Algebra.adjoin ℂ (insert X s)) : ∃ k, Ordered X S k p := by
  suffices ∀ q, (∃ k, Ordered X S k q) → ∃ k, Ordered X S k (p * q) by
    simpa using this 1 ⟨0, S.one_mem⟩
  induction hp using Algebra.adjoin_induction with
  | mem Y hY =>
    rintro q ⟨k, hq⟩
    rcases hY with rfl | hY
    · exact ⟨k + 1, 0, S.zero_mem, q, hq, by simp⟩
    · exact ⟨k, ordered_mul_left X S (hs hY) (hc Y hY) hq⟩
  | algebraMap c =>
    rintro q ⟨k, hq⟩
    exact ⟨k, ordered_mul_left X S (S.algebraMap_mem c)
      ⟨0, by rw [Algebra.commutes, sub_self, zero_smul]⟩ hq⟩
  | add p r _ _ ih ir =>
    intro q hq
    obtain ⟨k, hk⟩ := ih q hq
    obtain ⟨l, hl⟩ := ir q hq
    rw [add_mul]
    exact ⟨max k l, ordered_add X S (ordered_mono X S (le_max_left ..) hk)
      (ordered_mono X S (le_max_right ..) hl)⟩
  | mul p r _ _ ih ir =>
    intro q hq
    rw [mul_assoc]
    exact ih _ (ir q hq)

/-!

## B. Differentiation by commutators

-/

variable (Y : R n) (hX : Y * X - X * Y = 1) (hS : ∀ a ∈ S, Commute Y a)

include hX hS in
private lemma commutator_ordered_step {a : R n} (ha : a ∈ S) (b : R n) :
    Y * (a + X * b) - (a + X * b) * Y = b + X * (Y * b - b * Y) := by
  rw [mul_add, add_mul, (hS a ha).eq, ← mul_assoc Y, sub_eq_iff_eq_add.mp hX]
  noncomm_ring

include hX hS in
private lemma ordered_commutator {k : ℕ} {p : R n} (hp : Ordered X S (k + 1) p) :
    Ordered X S k (Y * p - p * Y) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    rw [commutator_ordered_step X S Y hX hS ha, (hS b hb).eq, sub_self, mul_zero, add_zero]
    exact hb
  | succ k ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    rw [commutator_ordered_step X S Y hX hS ha]
    exact ordered_add X S hb ⟨0, S.zero_mem, _, ih hb, by simp⟩

include hX hS in
private lemma eq_zero_of_euler {k : ℕ} {p : R n} (hp : Ordered X S k p) (m : ℕ)
    (h : ((m : ℂ) + 1) • p + X * (Y * p - p * Y) = 0) : p = 0 := by
  induction k generalizing p m <;>
    suffices Y * p - p * Y = 0 by
      rw [this, mul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
  case zero => exact sub_eq_zero.mpr (hS p hp).eq
  case succ k ih =>
    apply ih (ordered_commutator X S Y hX hS hp) (m + 1)
    have hd := congrArg (fun z => Y * z - z * Y) h
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc Y X,
      sub_eq_iff_eq_add.mp hX, mul_zero, zero_mul, sub_self] at hd
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, smul_sub]
    rw [← hd]
    noncomm_ring

include hX hS in
private lemma mem_of_commute {k : ℕ} {p : R n} (hp : Ordered X S k p)
    (h : Commute Y p) : p ∈ S := by
  cases k with
  | zero => exact hp
  | succ k =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    have hd := sub_eq_zero.mpr h.eq
    rw [commutator_ordered_step X S Y hX hS ha] at hd
    have hb' := eq_zero_of_euler X S Y hX hS hb 0 (by simpa using hd)
    simpa [hb'] using ha

/-!

## C. Faithfulness

-/

variable {B : Type*} [Ring B] [Algebra ℂ B] (π : R n →ₐ[ℂ] B)

include hX hS in
private lemma eq_zero_of_ordered (hπ : ∀ a ∈ S, π a = 0 → a = 0)
    {k : ℕ} {p : R n} (hp : Ordered X S k p) (h : π p = 0) : p = 0 := by
  induction k generalizing p with
  | zero => exact hπ p hp h
  | succ k ih =>
    apply hπ p _ h
    apply mem_of_commute X S Y hX hS hp
    exact sub_eq_zero.mp (ih (ordered_commutator X S Y hX hS hp) (by simp [h]))

private lemma exists_conjugate_coordinate
    (h : X ∈ Set.range (A n).position ∪ Set.range (A n).momentum) :
    ∃ Y, Y * X - X * Y = 1 ∧
      ∀ Z ∈ Set.range (A n).position ∪ Set.range (A n).momentum, Z ≠ X → Commute Y Z := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨I • (A n).momentum i, ?_, ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← neg_sub,
        CCRSystem.position_commutation_momentum, ite_eq_left rfl, smul_neg, smul_smul, I_mul_I]
      simp
    · rintro Z (⟨j, rfl⟩ | ⟨j, rfl⟩) hne
      · exact (show Commute ((A n).position j) ((A n).momentum i) from
          sub_eq_zero.mp (((A n).position_commutation_momentum j i).trans
            (ite_eq_right (fun e => hne (congrArg _ e))))).symm.smul_left I
      · exact ((A n).commute_momentum_momentum i j).smul_left I
  · refine ⟨-I • (A n).position i, ?_, ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
        CCRSystem.position_commutation_momentum, ite_eq_left rfl, smul_smul, neg_mul, I_mul_I]
      simp
    · rintro Z (⟨j, rfl⟩ | ⟨j, rfl⟩) hne
      · exact ((A n).commute_position_position i j).smul_left _
      · exact (show Commute ((A n).position i) ((A n).momentum j) from
          sub_eq_zero.mp (((A n).position_commutation_momentum i j).trans
            (ite_eq_right (fun e => hne (congrArg _ e.symm))))).smul_left _

variable [Nontrivial B]

private lemma eq_zero_of_mem_adjoin {s : Set (R n)} (hs : s.Finite)
    (hsub : s ⊆ Set.range (A n).position ∪ Set.range (A n).momentum) :
    ∀ p ∈ Algebra.adjoin ℂ s, π p = 0 → p = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [Algebra.adjoin_empty]
    intro p hp h
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hp
    rw [π.commutes] at h
    rw [(FaithfulSMul.algebraMap_injective ℂ B) (h.trans (map_zero _).symm), map_zero]
  | @insert X s hnot _ ih =>
    obtain ⟨hX, hs⟩ := Set.insert_subset_iff.mp hsub
    obtain ⟨Y, hY, hcomm⟩ := exists_conjugate_coordinate X hX
    have hc : ∀ Z ∈ s, ∃ c : ℂ, Z * X - X * Z = c • 1 := by
      rintro Z hZ
      rcases hs hZ with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hX with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        exact ⟨_, (A n).commutation_relation _ _⟩
    intro p hp h
    obtain ⟨k, hk⟩ := exists_ordered X (Algebra.adjoin ℂ s) Algebra.subset_adjoin hc hp
    refine eq_zero_of_ordered X _ Y hY ?_ π (ih hs) hk h
    intro a ha
    exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun Z hZ =>
      hcomm Z (hs hZ) (fun e => hnot (e ▸ hZ))

/-- Every representation of the polynomial CCR algebra of standard phase space in a
nonzero complex algebra is faithful. -/
lemma injective_algHom : Function.Injective π := by
  intro p q h
  apply sub_eq_zero.mp
  refine eq_zero_of_mem_adjoin π ((Set.finite_range _).union (Set.finite_range _))
    Set.Subset.rfl _ ?_ (by rw [map_sub, h, sub_self])
  rw [CCRSystem.adjoin_position_momentum_ccrSystem]
  exact Algebra.mem_top

end QuantumMechanics.PolynomialCCRAlgebra
