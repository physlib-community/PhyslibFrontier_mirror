/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.BosonicMode.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.Linarith
/-!

# Number eigenvalues of a bosonic mode

## i. Overview

Repeated annihilation of a number eigenstate must terminate because the number
operator has nonnegative expectation. Conversely, creation generates all occupation
numbers from any nonzero state killed by annihilation. No completeness of the
invariant domain or uniqueness of the vacuum is required.

## ii. Key results

- `BosonicMode.exists_nat_of_numberOperator_hasEigenvalue` gives number quantization.
- `BosonicMode.numberOperator_hasEigenvector_creation_pow` constructs the ladder.

## iii. Table of contents

- A. Descent of number eigenstates
- B. Raising from zero occupation

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, cyclotron ladder,
  https://arxiv.org/pdf/1606.06687#page=19. [ref: tong2016hall]

-/

@[expose] public section

namespace QuantumMechanics.BosonicMode

open Module End Complex
open scoped InnerProductSpace

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (m : BosonicMode D)

/-!

## A. Descent of number eigenstates

-/

/-- The real part of a number eigenvalue is nonnegative. -/
lemma numberOperator_hasEigenvector_re_nonneg {z : ℂ} {ψ : D}
    (h : m.numberOperator.HasEigenvector z ψ) : 0 ≤ z.re := by
  have he := m.inner_numberOperator ψ
  rw [h.apply_eq_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at he
  have hr := congrArg Complex.re he
  simp [← ofReal_pow] at hr
  exact nonneg_of_mul_nonneg_left (hr.symm ▸ sq_nonneg _ : 0 ≤ z.re * ‖ψ‖ ^ 2)
    (pow_pos (norm_pos_iff.mpr h.2) 2)

/-- Annihilation lowers any nonzero number eigenvalue by one. -/
lemma numberOperator_hasEigenvector_annihilation {z : ℂ} {ψ : D}
    (h : m.numberOperator.HasEigenvector z ψ) (hz : z ≠ 0) :
    m.numberOperator.HasEigenvector (z - 1) (m.annihilation ψ) := by
  have he := h.apply_eq_smul
  rw [numberOperator_apply] at he
  constructor
  · rw [mem_eigenspace_iff, numberOperator_apply, sub_smul, one_smul, eq_sub_iff_add_eq,
      ← m.annihilation_creation_apply, he, map_smul]
  · intro ha
    rw [ha, map_zero] at he
    exact smul_ne_zero hz h.2 he.symm

/-- Only natural numbers occur as eigenvalues of a bosonic number operator. -/
lemma exists_nat_of_numberOperator_hasEigenvalue {z : ℂ}
    (h : m.numberOperator.HasEigenvalue z) : ∃ n : ℕ, z = n := by
  obtain ⟨ψ, hψ⟩ := h.exists_hasEigenvector
  obtain ⟨k, hk⟩ := exists_nat_gt z.re
  clear h
  induction k generalizing z ψ with
  | zero => exact False.elim ((m.numberOperator_hasEigenvector_re_nonneg hψ).not_gt
      (by simpa using hk))
  | succ k ih =>
    by_cases hz : z = 0
    · exact ⟨0, by simpa⟩
    obtain ⟨n, hn⟩ := ih _ (m.numberOperator_hasEigenvector_annihilation hψ hz)
      (by simp at hk ⊢; linarith)
    exact ⟨n + 1, by rw [Nat.cast_succ, ← hn, sub_add_cancel]⟩

/-!

## B. Raising from zero occupation

-/

/-- Creation raises a number eigenstate by one quantum without annihilating it. -/
lemma numberOperator_hasEigenvector_creation {z : ℂ} {ψ : D}
    (h : m.numberOperator.HasEigenvector z ψ) :
    m.numberOperator.HasEigenvector (z + 1) (m.creation ψ) := by
  have he : m.annihilation (m.creation ψ) = (z + 1) • ψ := by
    rw [annihilation_creation_apply, ← numberOperator_apply, h.apply_eq_smul, add_smul,
      one_smul]
  constructor
  · rw [mem_eigenspace_iff, numberOperator_apply, he, map_smul]
  · intro hc
    rw [hc, map_zero] at he
    have hr := m.numberOperator_hasEigenvector_re_nonneg h
    apply smul_ne_zero _ h.2 he.symm
    intro hz
    have := congrArg Complex.re hz
    simp at this
    linarith

/-- Repeated creation from a nonzero zero-occupation state realizes every occupation number. -/
lemma numberOperator_hasEigenvector_creation_pow {Ω : D} (hΩ : Ω ≠ 0)
    (ha : m.annihilation Ω = 0) (n : ℕ) :
    m.numberOperator.HasEigenvector n ((m.creation ^ n) Ω) := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Nat.cast_zero]
    exact ⟨by rw [mem_eigenspace_iff, numberOperator_apply, ha, map_zero, zero_smul], hΩ⟩
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ]
    exact m.numberOperator_hasEigenvector_creation ih

end QuantumMechanics.BosonicMode
