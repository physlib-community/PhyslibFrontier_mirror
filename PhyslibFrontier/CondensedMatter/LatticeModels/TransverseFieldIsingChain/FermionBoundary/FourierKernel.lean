/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.TranslationPhase

/-!
# Fourier basis of the transverse-field Ising ring

## i. Overview

Each allowed momentum determines a phase for translation by one site.
The normalized plane waves form a complete orthonormal basis for either boundary sign.

## ii. Key results

- `fourierKernel_orthogonality` gives the overlap of two momentum modes.
- `fourierKernel_completeness` resolves the identity in the site basis.

## iii. Table of contents

- A. Normalized plane waves

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

variable (b : FermionBoundary) {n : ℕ}

/-! ## A. Normalized plane waves -/

/-- Amplitude of momentum mode `k` at site `j`, with positive exponential convention. -/
def fourierKernel (k j : Fin (n + 1)) : ℂ :=
  b.translationPhase k ^ j.val / Real.sqrt (n + 1 : ℝ)

/-- Moving to the next site multiplies the mode amplitude by its translation phase. -/
lemma fourierKernel_succ (k : Fin (n + 1)) (j : Fin n) :
    b.fourierKernel k j.succ = b.translationPhase k * b.fourierKernel k j.castSucc := by
  simp [fourierKernel, pow_succ', mul_div_assoc]

/-- Translating a plane wave past the last site gives its amplitude at the first site
multiplied by the fermion boundary sign. -/
lemma translationPhase_mul_fourierKernel_last (k : Fin (n + 1)) :
    b.translationPhase k * b.fourierKernel k (Fin.last n) =
      b.boundarySign * b.fourierKernel k 0 := by
  simp [fourierKernel, ← mul_div_assoc, ← pow_succ', translationPhase_pow]
  exact div_eq_mul_inv _ _

/-- The fermion plane waves are orthonormal on the ring. -/
lemma fourierKernel_orthogonality (k l : Fin (n + 1)) :
    ∑ j, star (b.fourierKernel k j) * b.fourierKernel l j = if k = l then 1 else 0 := by
  have overlap (j : Fin (n + 1)) :
      star (b.fourierKernel k j) * b.fourierKernel l j =
        (b.translationPhase l / b.translationPhase k) ^ j.val / (n + 1 : ℂ) := by
    rw [fourierKernel, fourierKernel, star_div₀, star_pow, star_translationPhase,
      Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, div_eq_mul_inv (b.translationPhase l), mul_pow, mul_comm (_ ^ _)]
  simp only [overlap, div_eq_mul_inv _ (n + 1 : ℂ), ← Finset.sum_mul]
  rw [← div_eq_mul_inv,
    Fin.sum_univ_eq_sum_range (fun j => (b.translationPhase l / b.translationPhase k) ^ j)]
  by_cases h : k = l
  · subst l
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [div_self (b.translationPhase_ne_zero k), hn]
  · have hne : b.translationPhase l / b.translationPhase k ≠ 1 := fun he =>
      h (b.translationPhase_injective
        ((div_eq_one_iff_eq (b.translationPhase_ne_zero k)).mp he).symm)
    have hb : b.boundarySign ≠ 0 := by cases b <;> simp [boundarySign]
    rw [geom_sum_eq hne, div_pow, translationPhase_pow, translationPhase_pow, div_self hb,
      sub_self, zero_div, zero_div, ite_eq_right h]

/-- Summing the mode projectors reproduces the identity in the site basis. -/
lemma fourierKernel_completeness (i j : Fin (n + 1)) :
    ∑ k, b.fourierKernel k i * star (b.fourierKernel k j) = if i = j then 1 else 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun k i => star (b.fourierKernel k i)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i k => b.fourierKernel k i
  have h : A * B = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact b.fourierKernel_orthogonality k l
  simpa only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply] using
    congrArg (fun M => M i j) (mul_eq_one_comm.mp h)

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
