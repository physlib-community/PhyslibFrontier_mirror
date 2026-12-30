/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.FourierKernel

/-!
# Opposite momenta on the transverse-field Ising ring

## i. Overview

Momentum reversal is taken modulo a reciprocal lattice vector. The half-step shift of
antiperiodic momenta changes the permutation of the mode labels.

## ii. Key results

- `translationPhase_oppositeMode` identifies reversal with complex conjugation.
- `fourierKernel_oppositeMode` gives the conjugate plane wave.

## iii. Table of contents

- A. Momentum reversal
- B. Plane waves

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

variable (b : FermionBoundary) {n : ℕ}

/-! ## A. Momentum reversal -/

/-- Label of the mode with momentum opposite to mode `k` modulo two pi. -/
def oppositeMode (k : Fin (n + 1)) : Fin (n + 1) :=
  match b with
  | periodic => if h : k.val = 0 then 0 else ⟨n + 1 - k.val, by omega⟩
  | antiperiodic => k.rev

open Real

/-- Except at zero momentum, opposite momenta in the interval from zero inclusive
to two pi exclusive sum to two pi. -/
lemma momentum_add_momentum_oppositeMode (k : Fin (n + 1)) (h : b.momentum n k ≠ 0) :
    b.momentum n k + b.momentum n (b.oppositeMode k) = 2 * π := by
  cases b with
  | periodic =>
    have hk : k.val ≠ 0 := by
      intro he
      exact h ((congrArg (periodic.momentum n) (Fin.ext he)).trans (periodic_momentum_zero n))
    simp only [oppositeMode, dite_eq_right hk, momentum, twist,
      Nat.cast_sub (by omega : k.val ≤ n + 1)]
    push_cast
    field_simp
    ring
  | antiperiodic =>
    simp only [oppositeMode, Fin.val_rev, momentum, twist]
    rw [Nat.cast_sub (by omega : k.val + 1 ≤ n + 1)]
    push_cast
    field_simp
    ring

/-- Reversing momentum conjugates the one-site translation phase. -/
lemma translationPhase_oppositeMode (k : Fin (n + 1)) :
    b.translationPhase (b.oppositeMode k) = star (b.translationPhase k) := by
  rw [star_translationPhase]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [translationPhase,
    translationPhase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  by_cases h : b.momentum n k = 0
  · have hk : k = 0 := (b.strictMono_momentum n).injective (le_antisymm
      (h.le.trans (b.momentum_nonneg n 0)) (b.strictMono_momentum n |>.monotone (Fin.zero_le k)))
    subst k
    cases b with
    | periodic => simp [oppositeMode, periodic_momentum_zero]
    | antiperiodic => rw [antiperiodic_momentum_zero] at h; exact absurd h (by positivity)
  rw [b.momentum_add_momentum_oppositeMode k h]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- Momentum reversal is an involution on both the periodic and antiperiodic momentum grids. -/
@[simp] lemma oppositeMode_oppositeMode (k : Fin (n + 1)) :
    b.oppositeMode (b.oppositeMode k) = k := by
  apply b.translationPhase_injective
  rw [translationPhase_oppositeMode, translationPhase_oppositeMode, star_star]

lemma sum_oppositeMode {M : Type*} [AddCommMonoid M] (f : Fin (n + 1) → M) :
    ∑ k, f (b.oppositeMode k) = ∑ k, f k :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (b.oppositeMode_oppositeMode)) f

/-! ## B. Plane waves -/

/-- Plane waves of opposite momenta are complex conjugates. -/
lemma fourierKernel_oppositeMode (k j : Fin (n + 1)) :
    b.fourierKernel (b.oppositeMode k) j = star (b.fourierKernel k j) := by
  simp [fourierKernel, translationPhase_oppositeMode]

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
