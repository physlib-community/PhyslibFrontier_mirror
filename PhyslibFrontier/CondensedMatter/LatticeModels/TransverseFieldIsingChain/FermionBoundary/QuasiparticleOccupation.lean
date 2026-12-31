/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.BogoliubovAnnihilationOperator
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.MomentumBlock

/-!
# Quasiparticle occupations in the transverse-field Ising chain

## i. Overview

The quasiparticle occupations are commuting projections. Unlike creation and annihilation,
each occupation preserves the spin parity sector selected by the fermion boundary condition.

## ii. Key results

- `quasiparticleOccupation_idempotent` expresses exclusion in each mode.
- `quasiparticleOccupation_commute` allows simultaneous occupation measurements.
- `quasiparticleOccupation_eq` separates the particle, hole and pairing contributions.
- `momentumBlock_eq_quasiparticleOccupation` diagonalizes each opposite-momentum block.

## iii. Table of contents

- A. Occupation projections
- B. Independent modes
- C. Momentum fermion expansion

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (54) and (55), <https://arxiv.org/pdf/2009.09208#page=14> and
  <https://arxiv.org/pdf/2009.09208#page=15>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) {n : ℕ}

/-! ## A. Occupation projections -/

/-- Number operator for Ising quasiparticles in momentum mode `k`. -/
def quasiparticleOccupation (k : Fin (n + 1)) :=
  star (C.bogoliubovAnnihilationOperator b k) * C.bogoliubovAnnihilationOperator b k

/-- The quasiparticle occupation is self-adjoint. -/
lemma star_quasiparticleOccupation (k : Fin (n + 1)) :
    star (C.quasiparticleOccupation b k) = C.quasiparticleOccupation b k := by
  rw [quasiparticleOccupation, star_mul, star_star]

/-- Quasiparticle occupation preserves total spin parity. -/
lemma spinParity_commute_quasiparticleOccupation (k : Fin (n + 1)) :
    Commute (spinParity Finset.univ) (C.quasiparticleOccupation b k) := by
  show _ * _ = _ * _
  rw [quasiparticleOccupation, ← mul_assoc, C.spinParity_mul_star_bogoliubovAnnihilationOperator,
    neg_mul, mul_assoc, C.spinParity_mul_bogoliubovAnnihilationOperator, mul_neg, neg_neg,
    mul_assoc]

/-- Annihilation leaves the quasiparticle mode empty. -/
lemma quasiparticleOccupation_mul_bogoliubovAnnihilationOperator (k : Fin (n + 1)) :
    C.quasiparticleOccupation b k * C.bogoliubovAnnihilationOperator b k = 0 := by
  rw [quasiparticleOccupation, mul_assoc, C.bogoliubovAnnihilationOperator_mul_self, mul_zero]

/-- Annihilation acts only on the occupied part of a quasiparticle mode. -/
lemma bogoliubovAnnihilationOperator_mul_quasiparticleOccupation (k : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * C.quasiparticleOccupation b k =
      C.bogoliubovAnnihilationOperator b k := by
  have h := C.bogoliubovAnnihilationOperator_star_anticommutation b k k
  rw [ite_eq_left rfl, ← eq_sub_iff_add_eq] at h
  rw [quasiparticleOccupation, ← mul_assoc, h, sub_mul, one_mul,
    ← quasiparticleOccupation,
    C.quasiparticleOccupation_mul_bogoliubovAnnihilationOperator, sub_zero]

/-- Each quasiparticle occupation is a projection onto the occupied mode. -/
lemma quasiparticleOccupation_idempotent (k : Fin (n + 1)) :
    IsIdempotentElem (C.quasiparticleOccupation b k) := by
  show _ * _ = _
  exact (mul_assoc _ _ _).trans (congrArg (star (C.bogoliubovAnnihilationOperator b k) * ·)
    (C.bogoliubovAnnihilationOperator_mul_quasiparticleOccupation b k))

/-! ## B. Independent modes -/

/-- Annihilating a quasiparticle commutes with occupation in a different mode. -/
lemma quasiparticleOccupation_commute_bogoliubovAnnihilationOperator {k l : Fin (n + 1)}
    (h : k ≠ l) :
    Commute (C.quasiparticleOccupation b k) (C.bogoliubovAnnihilationOperator b l) := by
  have ha := C.bogoliubovAnnihilationOperator_anticommutation b k l
  have hc := C.bogoliubovAnnihilationOperator_star_anticommutation b l k
  rw [ite_eq_right h.symm, add_comm (_ * _), ← eq_neg_iff_add_eq_zero] at hc
  show _ * _ = _ * _
  rw [quasiparticleOccupation, mul_assoc, eq_neg_of_add_eq_zero_left ha, mul_neg,
    ← mul_assoc, hc, neg_mul, neg_neg, mul_assoc]

/-- Quasiparticle occupations commute for every pair of modes. -/
lemma quasiparticleOccupation_commute (k l : Fin (n + 1)) :
    Commute (C.quasiparticleOccupation b k) (C.quasiparticleOccupation b l) := by
  by_cases h : k = l
  · subst l
    exact Commute.refl _
  have ha := C.quasiparticleOccupation_commute_bogoliubovAnnihilationOperator b h
  refine Commute.mul_right ?_ ha
  show _ * _ = _ * _
  simpa only [star_mul, C.star_quasiparticleOccupation] using congrArg star ha.eq.symm

/-! ## C. Momentum fermion expansion -/

/-- Quasiparticle occupation combines particle and hole probabilities with a pairing term. -/
lemma quasiparticleOccupation_eq (k : Fin (n + 1)) :
    C.quasiparticleOccupation b k =
      cos (C.bogoliubovAngle b k) ^ 2 •
        (star (b.momentumAnnihilationOperator k) * b.momentumAnnihilationOperator k) +
      sin (C.bogoliubovAngle b k) ^ 2 •
        (b.momentumAnnihilationOperator (b.oppositeMode k) *
          star (b.momentumAnnihilationOperator (b.oppositeMode k))) +
      (cos (C.bogoliubovAngle b k) * sin (C.bogoliubovAngle b k)) • Complex.I •
        (star (b.momentumAnnihilationOperator k) *
          star (b.momentumAnnihilationOperator (b.oppositeMode k)) -
          b.momentumAnnihilationOperator (b.oppositeMode k) *
            b.momentumAnnihilationOperator k) := by
  rw [quasiparticleOccupation, C.star_bogoliubovAnnihilationOperator,
    bogoliubovAnnihilationOperator]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_comm Complex.I (cos _),
    smul_comm Complex.I (sin _), smul_smul, ← sq, Complex.I_sq, neg_one_smul, smul_neg,
    mul_comm (sin _) (cos _), smul_sub]
  abel

/-- Each momentum block contributes half the energy of the two opposite quasiparticle
modes relative to half filling. -/
lemma momentumBlock_eq_quasiparticleOccupation (k : Fin (n + 1)) :
    C.momentumBlock b k = (C.dispersion (b.momentum n k) / 2) •
      (C.quasiparticleOccupation b k + C.quasiparticleOccupation b (b.oppositeMode k) - 1) := by
  have hole (l : Fin (n + 1)) := b.momentumAnnihilationOperator_star_anticommutation l l
  simp only [ite_true, ← eq_sub_iff_add_eq] at hole
  rw [C.momentumBlock_eq_dispersion_smul, mul_smul _ Complex.I, Complex.coe_smul,
    Complex.coe_smul, C.quasiparticleOccupation_eq, C.quasiparticleOccupation_eq,
    b.oppositeMode_oppositeMode, C.cos_bogoliubovAngle_oppositeMode,
    C.sin_bogoliubovAngle_oppositeMode_sq, C.cos_bogoliubovAngle_mul_sin_oppositeMode,
    hole, hole, eq_neg_of_add_eq_zero_left
      (b.star_momentumAnnihilationOperator_anticommutation (b.oppositeMode k) k),
    eq_neg_of_add_eq_zero_left (b.momentumAnnihilationOperator_anticommutation k
      (b.oppositeMode k))]
  congr 1
  rw [cos_two_mul_eq_one_sub, sin_two_mul, cos_sq']
  module

end Physlib.CondensedMatter.TransverseFieldIsingChain
