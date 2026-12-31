/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.QuasiparticleOccupation

/-!
# Diagonal Hamiltonian of the transverse-field Ising chain

## i. Overview

The Bogoliubov occupations diagonalize the momentum Hamiltonian on the full Fock space.
For the periodic spin chain only the parity sector opposite to the boundary sign is physical.
A single quasiparticle changes parity, so its energy need not be a level spacing within
that sector.

## ii. Key results

- `momentumHamiltonian_eq_quasiparticleHamiltonian` diagonalizes the full momentum grid.
- `spinHamiltonian_apply_eq_quasiparticleHamiltonian` gives the physical sector identity.

## iii. Table of contents

- A. Diagonal form
- B. Mode energies

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (54) and (55), <https://arxiv.org/pdf/2009.09208#page=14> and
  <https://arxiv.org/pdf/2009.09208#page=15>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real QuantumMechanics

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) {n : ℕ}

/-! ## A. Diagonal form -/

/-- The sum of quasiparticle occupation energies relative to half filling on the full
momentum grid. -/
def quasiparticleHamiltonian (n : ℕ) :=
  ∑ k : Fin (n + 1), C.dispersion (b.momentum n k) •
    (C.quasiparticleOccupation b k - (1 / 2 : ℝ) • 1)

/-- The momentum Hamiltonian is diagonal in the commuting quasiparticle occupations. -/
lemma momentumHamiltonian_eq_quasiparticleHamiltonian (n : ℕ) :
    C.momentumHamiltonian b n = C.quasiparticleHamiltonian b n := by
  let E := fun k : Fin (n + 1) => C.dispersion (b.momentum n k) •
    (C.quasiparticleOccupation b k - (1 / 2 : ℝ) • 1)
  have block (k : Fin (n + 1)) : C.momentumBlock b k =
      (1 / 2 : ℝ) • (E k + E (b.oppositeMode k)) := by
    simp only [E, C.momentumBlock_eq_quasiparticleOccupation, C.dispersion_momentum_oppositeMode]
    module
  rw [C.momentumHamiltonian_eq_sum_momentumBlock]
  simp only [block, ← Finset.smul_sum, Finset.sum_add_distrib, b.sum_oppositeMode E]
  rw [← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rfl

/-- The periodic spin Hamiltonian acts diagonally in quasiparticle occupations on the
parity sector opposite to the fermion boundary sign. -/
lemma spinHamiltonian_apply_eq_quasiparticleHamiltonian (ψ : FermionicFockSpace (Fin (n + 1)))
    (hψ : spinParity Finset.univ ψ = (-b.boundarySign) • ψ) :
    C.spinHamiltonian n ψ = C.quasiparticleHamiltonian b n ψ := by
  rw [C.spinHamiltonian_apply_eq_momentumHamiltonian b n ψ hψ,
    C.momentumHamiltonian_eq_quasiparticleHamiltonian]

/-! ## B. Mode energies -/

/-- The diagonal quasiparticle Hamiltonian is self-adjoint. -/
lemma star_quasiparticleHamiltonian (n : ℕ) :
    star (C.quasiparticleHamiltonian b n) = C.quasiparticleHamiltonian b n := by
  rw [← C.momentumHamiltonian_eq_quasiparticleHamiltonian, C.star_momentumHamiltonian]

/-- Every quasiparticle occupation is conserved by the diagonal Hamiltonian. -/
lemma quasiparticleHamiltonian_commute_quasiparticleOccupation (k : Fin (n + 1)) :
    Commute (C.quasiparticleHamiltonian b n) (C.quasiparticleOccupation b k) := by
  show _ * _ = _ * _
  simp only [quasiparticleHamiltonian, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
  exact Finset.sum_congr rfl fun l _ => by rw [(C.quasiparticleOccupation_commute b l k).eq]

/-- Annihilating a quasiparticle lowers the full Fock space energy by the dispersion
at its momentum. -/
lemma bogoliubovAnnihilationOperator_mul_quasiparticleHamiltonian_sub (k : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * C.quasiparticleHamiltonian b n -
      C.quasiparticleHamiltonian b n * C.bogoliubovAnnihilationOperator b k =
      C.dispersion (b.momentum n k) • C.bogoliubovAnnihilationOperator b k := by
  simp only [quasiparticleHamiltonian, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul,
    mul_one, one_mul, ← smul_sub, sub_sub_sub_cancel_right]
  rw [Finset.sum_eq_single k]
  · rw [C.bogoliubovAnnihilationOperator_mul_quasiparticleOccupation,
      C.quasiparticleOccupation_mul_bogoliubovAnnihilationOperator, sub_zero]
  · intro l _ h
    rw [(C.quasiparticleOccupation_commute_bogoliubovAnnihilationOperator b h).eq,
      sub_self, smul_zero]
  · simp

/-- Creating a quasiparticle raises the full Fock space energy by the dispersion
at its momentum. -/
lemma quasiparticleHamiltonian_mul_star_bogoliubovAnnihilationOperator_sub (k : Fin (n + 1)) :
    C.quasiparticleHamiltonian b n * star (C.bogoliubovAnnihilationOperator b k) -
      star (C.bogoliubovAnnihilationOperator b k) * C.quasiparticleHamiltonian b n =
      C.dispersion (b.momentum n k) • star (C.bogoliubovAnnihilationOperator b k) := by
  simpa only [star_sub, star_mul, star_smul, star_trivial, C.star_quasiparticleHamiltonian]
    using congrArg star (C.bogoliubovAnnihilationOperator_mul_quasiparticleHamiltonian_sub b k)

end Physlib.CondensedMatter.TransverseFieldIsingChain
