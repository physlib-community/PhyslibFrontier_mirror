/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.MomentumBond
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.QuadraticHamiltonian

/-!
# Momentum Hamiltonian of the transverse-field Ising chain

## i. Overview

The Fourier transform groups the fermion Hamiltonian into terms coupling opposite
momenta. The real part of the coefficient controls the occupation energy and its
imaginary part controls pairing. The sum runs over the full grid, including any
modes that are their own opposites.

## ii. Key results

- `quadraticHamiltonian_eq_momentumHamiltonian` gives the full Fock space identity.
- `spinHamiltonian_apply_eq_momentumHamiltonian` restricts it to physical spin states.

## iii. Table of contents

- A. Hamiltonian in momentum space

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics

/-! ## A. Hamiltonian in momentum space -/

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) (n : ℕ)

/-- Fermion Hamiltonian in momentum space for a ring of `n + 1` sites. -/
def momentumHamiltonian :=
  C.exchangeEnergy • (∑ k : Fin (n + 1),
    ((C.fieldRatio : ℂ) - b.translationPhase k) • b.momentumBond k)

/-- Fourier transformation of the quadratic Ising Hamiltonian couples only opposite
momenta. -/
lemma quadraticHamiltonian_eq_momentumHamiltonian :
    C.quadraticHamiltonian b n = C.momentumHamiltonian b n := by
  simp only [quadraticHamiltonian, majoranaOperator_mul_skewMajorana, momentumHamiltonian,
    sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, b.sum_momentumBond,
    b.sum_translationPhase_smul_momentumBond, Complex.coe_smul, smul_neg, smul_sub,
    neg_smul, smul_smul]
  rw [mul_comm C.exchangeEnergy]
  abel

/-- The momentum Hamiltonian is self-adjoint for either choice of fermion boundary sign. -/
lemma star_momentumHamiltonian :
    star (C.momentumHamiltonian b n) = C.momentumHamiltonian b n := by
  rw [momentumHamiltonian, star_smul, star_trivial, star_sum]
  congr 1
  refine Eq.trans ?_ (b.sum_oppositeMode (fun k : Fin (n + 1) =>
    ((C.fieldRatio : ℂ) - b.translationPhase k) • b.momentumBond k))
  simp only [star_smul, star_sub, Complex.star_def, Complex.conj_ofReal, b.star_momentumBond,
    b.translationPhase_oppositeMode]

/-- On states of parity opposite to the fermion boundary sign, the periodic spin
Hamiltonian acts as the momentum Hamiltonian. -/
lemma spinHamiltonian_apply_eq_momentumHamiltonian (ψ : FermionicFockSpace (Fin (n + 1)))
    (hψ : spinParity Finset.univ ψ = (-b.boundarySign) • ψ) :
    C.spinHamiltonian n ψ = C.momentumHamiltonian b n ψ := by
  rw [C.spinHamiltonian_apply_eq_quadraticHamiltonian b n ψ hψ,
    C.quadraticHamiltonian_eq_momentumHamiltonian]

end Physlib.CondensedMatter.TransverseFieldIsingChain
