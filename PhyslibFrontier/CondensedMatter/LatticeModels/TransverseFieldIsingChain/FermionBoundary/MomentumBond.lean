/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.MomentumAnnihilationOperator

/-!
# Fourier decomposition of Majorana bonds in the Ising ring

## i. Overview

The on-site and nearest-neighbor Majorana products couple the same pairs of modes.
The nearest-neighbor coupling carries an extra translation phase, including on the
closing bond of the ring.

## ii. Key results

- `sum_momentumBond` gives the on-site coupling.
- `sum_translationPhase_smul_momentumBond` gives the nearest-neighbor coupling.

## iii. Table of contents

- A. Majorana products in momentum space
- B. Site sums

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

variable (b : FermionBoundary) {n : ℕ}

open QuantumMechanics FermionicFockSpace

/-! ## A. Majorana products in momentum space -/

/-- Contribution of mode `k` to the sum of on-site products of the skew Majorana
and the self-adjoint Majorana, in that order. -/
def momentumBond (k : Fin (n + 1)) :=
  (star (b.momentumAnnihilationOperator k) - b.momentumAnnihilationOperator (b.oppositeMode k)) *
    (star (b.momentumAnnihilationOperator (b.oppositeMode k)) + b.momentumAnnihilationOperator k)

/-- Each mode contributes occupation and pairing terms to the on-site Majorana coupling. -/
lemma momentumBond_eq (k : Fin (n + 1)) :
    b.momentumBond k =
      star (b.momentumAnnihilationOperator k) * b.momentumAnnihilationOperator k +
      star (b.momentumAnnihilationOperator (b.oppositeMode k)) *
        b.momentumAnnihilationOperator (b.oppositeMode k) - 1 +
      star (b.momentumAnnihilationOperator k) *
        star (b.momentumAnnihilationOperator (b.oppositeMode k)) -
      b.momentumAnnihilationOperator (b.oppositeMode k) * b.momentumAnnihilationOperator k := by
  have h := b.momentumAnnihilationOperator_star_anticommutation
    (b.oppositeMode k) (b.oppositeMode k)
  rw [ite_eq_left rfl] at h
  rw [momentumBond, sub_mul, mul_add, mul_add, ← h]
  abel

/-- Opposite momenta contribute mutually adjoint terms to the on-site Majorana coupling. -/
lemma star_momentumBond (k : Fin (n + 1)) :
    star (b.momentumBond k) = b.momentumBond (b.oppositeMode k) := by
  have ha := b.momentumAnnihilationOperator_anticommutation k (b.oppositeMode k)
  have hc := b.star_momentumAnnihilationOperator_anticommutation (b.oppositeMode k) k
  simp only [momentumBond_eq, oppositeMode_oppositeMode, star_sub, star_add, star_mul,
    star_star, star_one]
  rw [eq_neg_of_add_eq_zero_left ha, eq_neg_of_add_eq_zero_left hc]
  abel

/-! ## B. Site sums -/

lemma sum_smul_momentumBond (w : Fin (n + 1) → ℂ) :
    ∑ k, w k • b.momentumBond k = ∑ j, skewMajorana j *
      (∑ k, (w k * b.fourierKernel k j) •
        (star (b.momentumAnnihilationOperator (b.oppositeMode k)) +
          b.momentumAnnihilationOperator k)) := by
  simp only [momentumBond, ← sum_fourierKernel_smul_skewMajorana, Finset.sum_mul,
    smul_mul_assoc, Finset.smul_sum, smul_smul, Finset.mul_sum, mul_smul_comm]
  exact Finset.sum_comm

/-- The on-site Majorana coupling summed over momenta is minus the total transverse spin. -/
lemma sum_momentumBond :
    ∑ k : Fin (n + 1), b.momentumBond k = -(∑ j : Fin (n + 1), pauliX j) := by
  simpa only [one_smul, one_mul, ← majoranaOperator_eq_sum, skewMajorana_mul_majoranaOperator,
    Finset.sum_neg_distrib] using b.sum_smul_momentumBond (fun _ : Fin (n + 1) => 1)

/-- Weighting the Fourier components of the on-site Majorana coupling by their translation
phases gives the nearest-neighbor coupling with the fermion boundary sign. -/
lemma sum_translationPhase_smul_momentumBond :
    ∑ k : Fin (n + 1), b.translationPhase k • b.momentumBond k =
      (∑ i : Fin n, skewMajorana i.castSucc * majoranaOperator i.succ) +
        b.boundarySign • (skewMajorana (Fin.last n) * majoranaOperator 0) := by
  rw [sum_smul_momentumBond, Fin.sum_univ_castSucc]
  simp only [← fourierKernel_succ, translationPhase_mul_fourierKernel_last, mul_smul,
    ← Finset.smul_sum, ← majoranaOperator_eq_sum, mul_smul_comm]

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
