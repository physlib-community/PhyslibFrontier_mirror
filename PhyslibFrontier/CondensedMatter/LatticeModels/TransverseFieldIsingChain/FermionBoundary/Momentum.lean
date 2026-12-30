/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.Basic

/-!
# Quantized fermion momenta in the transverse-field Ising chain

## i. Overview

The boundary phase shifts each momentum by the twist divided by the ring size.

## ii. Key results

- `FermionBoundary.exp_momentum` gives the phase after one circuit.

## iii. Table of contents

- A. Quantized momenta

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

open Real Filter Topology

variable (b : FermionBoundary) (n : ℕ)

/-! ## A. Quantized momenta -/

/-- Momentum of a fermion mode in units of inverse lattice spacing on `n + 1` sites. -/
def momentum (j : Fin (n + 1)) : ℝ :=
  (b.twist + j.val * (2 * π)) / (n + 1 : ℝ)

lemma momentum_zero : b.momentum n 0 = b.twist / (n + 1 : ℝ) := by
  simp [momentum]

lemma periodic_momentum_zero : periodic.momentum n 0 = 0 := by
  simp [momentum_zero, twist]

lemma antiperiodic_momentum_zero : antiperiodic.momentum n 0 = π / (n + 1 : ℝ) :=
  antiperiodic.momentum_zero n

lemma strictMono_momentum : StrictMono (b.momentum n) := by
  intro i j hij
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity : 0 < 2 * π)) _)
    (by positivity)

lemma momentum_nonneg (j : Fin (n + 1)) : 0 ≤ b.momentum n j := by
  rw [momentum]
  have := b.twist_nonneg
  positivity

lemma momentum_le_two_pi_sub (j : Fin (n + 1)) :
    b.momentum n j ≤ 2 * π - b.momentum n 0 := by
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [momentum_zero, momentum, le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
  linarith [b.twist_le_pi, mul_le_mul_of_nonneg_right hj pi_pos.le]

lemma momentum_lt_two_pi (j : Fin (n + 1)) : b.momentum n j < 2 * π := by
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [momentum, div_lt_iff₀ (by positivity)]
  linarith [b.twist_le_pi, mul_le_mul_of_nonneg_right hj pi_pos.le, pi_pos]

/-- Each allowed momentum gives the prescribed fermion sign after one circuit. -/
lemma exp_momentum (j : Fin (n + 1)) :
    Complex.exp (((n + 1 : ℝ) * b.momentum n j : ℝ) * Complex.I) =
      match b with
      | periodic => (1 : ℂ)
      | antiperiodic => -1 := by
  rw [momentum, mul_div_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)]
  push_cast
  rw [add_mul, mul_assoc, Complex.exp_add, Complex.exp_natCast_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]
  cases b <;> simp [twist, Complex.exp_pi_mul_I]

/-- The smallest nonnegative allowed momentum maximizes the cosine on periodic
and antiperiodic grids. -/
lemma cos_momentum_le (j : Fin (n + 1)) :
    cos (b.momentum n j) ≤ cos (b.momentum n 0) := by
  by_cases h : b.momentum n j ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi (b.momentum_nonneg n 0) h
      ((b.strictMono_momentum n).monotone (Fin.zero_le j))
  · rw [← cos_two_pi_sub (b.momentum n j)]
    exact cos_le_cos_of_nonneg_of_le_pi (b.momentum_nonneg n 0) (by linarith)
      (by linarith [b.momentum_le_two_pi_sub n j])

/-- The smallest nonnegative allowed fermion momentum tends to zero as a periodic
or antiperiodic ring grows. -/
lemma tendsto_momentum_zero :
    Tendsto (fun n => b.momentum n 0) atTop (𝓝 0) := by
  simpa [momentum_zero, div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b.twist

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
