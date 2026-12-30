/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.BogoliubovAngle
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.MomentumHamiltonian

/-!
# Opposite-momentum blocks of the Ising Hamiltonian

## i. Overview

Each block averages the contributions of a momentum and its opposite. This convention
allows a sum over the full momentum grid without special weights for modes that are
their own opposites. The normal term counts particles relative to half filling.
The pairing term creates or destroys two particles of opposite momentum.

## ii. Key results

- `momentumHamiltonian_eq_sum_momentumBlock` gives the block decomposition.
- `momentumBlock_eq` separates occupation and pairing terms.
- `momentumBlock_eq_dispersion_smul` expresses both coefficients using the rotation angle.

## iii. Table of contents

- A. Self-adjoint blocks
- B. Normal and pairing energies

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real QuantumMechanics

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) {n : ℕ}

/-! ## A. Self-adjoint blocks -/

/-- Energy contribution per mode after averaging over opposite momenta. -/
def momentumBlock (k : Fin (n + 1)) :=
  C.exchangeEnergy • ((1 / 2 : ℂ) •
    (((C.fieldRatio : ℂ) - b.translationPhase k) • b.momentumBond k +
    ((C.fieldRatio : ℂ) - b.translationPhase (b.oppositeMode k)) •
      b.momentumBond (b.oppositeMode k)))

/-- Opposite modes contribute the same block to the Ising Hamiltonian. -/
lemma momentumBlock_oppositeMode (k : Fin (n + 1)) :
    C.momentumBlock b (b.oppositeMode k) = C.momentumBlock b k := by
  simp only [momentumBlock, b.oppositeMode_oppositeMode, add_comm]

/-- Each opposite-momentum block is self-adjoint. -/
lemma star_momentumBlock (k : Fin (n + 1)) :
    star (C.momentumBlock b k) = C.momentumBlock b k := by
  simp only [momentumBlock, star_smul, star_trivial, star_add, star_sub, b.star_momentumBond,
    ← b.translationPhase_oppositeMode, b.oppositeMode_oppositeMode]
  simp [add_comm]

/-- The momentum Hamiltonian is the sum of self-adjoint blocks over the full grid. -/
lemma momentumHamiltonian_eq_sum_momentumBlock (n : ℕ) :
    C.momentumHamiltonian b n = ∑ k : Fin (n + 1), C.momentumBlock b k := by
  simp only [momentumHamiltonian, momentumBlock, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [b.sum_oppositeMode (fun k : Fin (n + 1) =>
    ((C.fieldRatio : ℂ) - b.translationPhase k) • b.momentumBond k)]
  congr 1
  module

/-- On the physical parity sector the periodic Ising Hamiltonian acts as the sum of
opposite-momentum blocks. -/
lemma spinHamiltonian_apply_eq_sum_momentumBlock (ψ : FermionicFockSpace (Fin (n + 1)))
    (hψ : spinParity Finset.univ ψ = (-b.boundarySign) • ψ) :
    C.spinHamiltonian n ψ = (∑ k : Fin (n + 1), C.momentumBlock b k) ψ := by
  rw [C.spinHamiltonian_apply_eq_momentumHamiltonian b n ψ hψ,
    C.momentumHamiltonian_eq_sum_momentumBlock]

/-! ## B. Normal and pairing energies -/

/-- The cosine of momentum shifts the occupation energy and the sine sets the
pairing strength. -/
lemma momentumBlock_eq (k : Fin (n + 1)) :
    C.momentumBlock b k = C.exchangeEnergy •
      (((C.fieldRatio : ℂ) - ↑(cos (b.momentum n k))) •
        (star (b.momentumAnnihilationOperator k) * b.momentumAnnihilationOperator k +
          star (b.momentumAnnihilationOperator (b.oppositeMode k)) *
            b.momentumAnnihilationOperator (b.oppositeMode k) - 1) +
      (-(sin (b.momentum n k) : ℂ) * Complex.I) •
        (star (b.momentumAnnihilationOperator k) *
          star (b.momentumAnnihilationOperator (b.oppositeMode k)) -
          b.momentumAnnihilationOperator (b.oppositeMode k) *
            b.momentumAnnihilationOperator k)) := by
  rw [momentumBlock, b.translationPhase_oppositeMode, b.momentumBond_eq,
    b.momentumBond_eq, b.oppositeMode_oppositeMode]
  rw [eq_neg_of_add_eq_zero_left (b.momentumAnnihilationOperator_anticommutation k
    (b.oppositeMode k)), eq_neg_of_add_eq_zero_left
    (b.star_momentumAnnihilationOperator_anticommutation (b.oppositeMode k) k)]
  have hp : b.translationPhase k = (cos (b.momentum n k) : ℂ) +
      (sin (b.momentum n k) : ℂ) * Complex.I := by
    rw [← b.translationPhase_re, ← b.translationPhase_im, Complex.re_add_im]
  rw [hp]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  module

/-- The dispersion and twice the Bogoliubov angle determine the normal and pairing
energies of an opposite-momentum block. -/
lemma momentumBlock_eq_dispersion_smul (k : Fin (n + 1)) :
    C.momentumBlock b k = (C.dispersion (b.momentum n k) / 2) •
      ((cos (2 * C.bogoliubovAngle b k) : ℂ) •
        (star (b.momentumAnnihilationOperator k) * b.momentumAnnihilationOperator k +
          star (b.momentumAnnihilationOperator (b.oppositeMode k)) *
            b.momentumAnnihilationOperator (b.oppositeMode k) - 1) +
      ((sin (2 * C.bogoliubovAngle b k) : ℂ) * Complex.I) •
        (star (b.momentumAnnihilationOperator k) *
          star (b.momentumAnnihilationOperator (b.oppositeMode k)) -
          b.momentumAnnihilationOperator (b.oppositeMode k) *
            b.momentumAnnihilationOperator k)) := by
  rw [C.momentumBlock_eq, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    mul_smul _ Complex.I, mul_smul _ Complex.I]
  simp only [Complex.coe_smul, smul_add]
  simp only [smul_smul, div_mul_eq_mul_div,
    C.dispersion_mul_cos_two_mul_bogoliubovAngle, C.dispersion_mul_sin_two_mul_bogoliubovAngle]
  ring_nf

/-- A gapless momentum contributes no energy to the Hamiltonian. -/
lemma momentumBlock_eq_zero_of_dispersion_eq_zero (k : Fin (n + 1))
    (h : C.dispersion (b.momentum n k) = 0) : C.momentumBlock b k = 0 := by
  rw [C.momentumBlock_eq_dispersion_smul, h, zero_div, zero_smul]

/-- A mode equal to its own opposite contributes only a shifted occupation energy. -/
lemma momentumBlock_of_oppositeMode_eq (k : Fin (n + 1)) (h : b.oppositeMode k = k) :
    C.momentumBlock b k = (C.exchangeEnergy * (C.fieldRatio - cos (b.momentum n k))) •
      ((2 : ℂ) • (star (b.momentumAnnihilationOperator k) * b.momentumAnnihilationOperator k) -
        1) := by
  have hs := congrArg Complex.im (b.translationPhase_oppositeMode k)
  rw [h] at hs
  simp [b.translationPhase_im] at hs
  have hz : sin (b.momentum n k) = 0 := by linarith
  rw [C.momentumBlock_eq, h, hz, Complex.ofReal_zero, neg_zero, zero_mul, zero_smul,
    add_zero, ← Complex.ofReal_sub, Complex.coe_smul, smul_smul, two_smul]

end Physlib.CondensedMatter.TransverseFieldIsingChain
