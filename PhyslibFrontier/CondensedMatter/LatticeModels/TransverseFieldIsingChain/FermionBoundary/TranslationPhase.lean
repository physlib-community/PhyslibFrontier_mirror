/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.Momentum

/-!
# Translation phases of the transverse-field Ising ring

## i. Overview

Each allowed momentum determines a phase for translation by one site.
The phase accumulated around the ring is fixed by the fermion boundary condition.

## ii. Key results

- `translationPhase_pow` gives the phase after one circuit.

## iii. Table of contents

- A. Translation phases

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

open Real

variable (b : FermionBoundary) {n : ℕ}

/-! ## A. Translation phases -/

/-- Phase acquired by a fermion plane wave over one lattice spacing. -/
def translationPhase (k : Fin (n + 1)) : ℂ :=
  Complex.exp (b.momentum n k * Complex.I)

lemma translationPhase_re (k : Fin (n + 1)) :
    (b.translationPhase k).re = cos (b.momentum n k) := by
  simp [translationPhase, Complex.exp_re]

lemma translationPhase_im (k : Fin (n + 1)) :
    (b.translationPhase k).im = sin (b.momentum n k) := by
  simp [translationPhase, Complex.exp_im]

lemma translationPhase_ne_zero (k : Fin (n + 1)) : b.translationPhase k ≠ 0 :=
  Complex.exp_ne_zero _

lemma star_translationPhase (k : Fin (n + 1)) :
    star (b.translationPhase k) = (b.translationPhase k)⁻¹ := by
  simp [translationPhase, ← Complex.exp_conj, Complex.exp_neg]

/-- A full circuit multiplies a plane wave by the fermion boundary sign. -/
lemma translationPhase_pow (k : Fin (n + 1)) :
    b.translationPhase k ^ (n + 1) = b.boundarySign := by
  rw [translationPhase, ← Complex.exp_natCast_mul, ← mul_assoc]
  have h := b.exp_momentum n k
  push_cast at h ⊢
  rw [h]
  cases b <;> rfl

/-- Distinct allowed momenta give distinct translation phases. -/
lemma translationPhase_injective : Function.Injective (b.translationPhase (n := n)) := by
  intro k l h
  apply (b.strictMono_momentum n).injective
  apply Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
    ⟨b.momentum_nonneg n k, b.momentum_lt_two_pi n k⟩
    ⟨b.momentum_nonneg n l, b.momentum_lt_two_pi n l⟩
  exact Subtype.ext h

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
