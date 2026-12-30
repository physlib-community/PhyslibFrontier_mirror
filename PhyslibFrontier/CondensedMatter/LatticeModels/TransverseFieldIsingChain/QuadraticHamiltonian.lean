/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.AnnihilationOperator
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.SpinHamiltonian

/-!
# Quadratic fermion Hamiltonians of the transverse-field Ising chain

## i. Overview

Each fermion boundary condition reproduces one parity sector of the periodic spin chain.

## ii. Key results

- `spinHamiltonian_apply_eq_quadraticHamiltonian` identifies the physical parity block.

## iii. Table of contents

- A. Quadratic Hamiltonian in each parity sector

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (36) and (37), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=12>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace

/-! ## A. Quadratic Hamiltonian in each parity sector -/

variable (C : TransverseFieldIsingChain) variable (b : FermionBoundary) (n : ℕ)

/-- Quadratic Majorana Hamiltonian of the transverse-field Ising chain on the full Fock space. -/
def quadraticHamiltonian :=
  (-C.exchangeEnergy : ℝ) •
    ((∑ i : Fin n, skewMajorana i.castSucc * majoranaOperator i.succ) +
      b.boundarySign • (skewMajorana (Fin.last n) * majoranaOperator 0)) -
  (C.fieldRatio * C.exchangeEnergy) • (∑ i : Fin (n + 1), majoranaOperator i * skewMajorana i)

/-- The periodic transverse-field Ising Hamiltonian agrees with its quadratic fermion form
on states of parity opposite to the fermion boundary sign. -/
lemma spinHamiltonian_apply_eq_quadraticHamiltonian (ψ : FermionicFockSpace (Fin (n + 1)))
    (hψ : spinParity Finset.univ ψ = (-b.boundarySign) • ψ) :
    C.spinHamiltonian n ψ = C.quadraticHamiltonian b n ψ := by
  simp only [spinHamiltonian, quadraticHamiltonian, skewMajorana_mul_majoranaOperator_succ,
    majoranaOperator_mul_skewMajorana, skewMajorana_last_mul_majoranaOperator_zero]
  cases b <;> simp [FermionBoundary.boundarySign] at hψ ⊢ <;> simp [hψ]

/-- The site-fermion Hamiltonian consists of nearest-neighbor hopping and pairing terms
and a field term proportional to the occupation relative to half filling. -/
lemma quadraticHamiltonian_in_terms_of_annihilationOperator :
    C.quadraticHamiltonian b n =
      (-C.exchangeEnergy : ℝ) •
        ((∑ i : Fin n,
          (star (annihilationOperator i.castSucc) - annihilationOperator i.castSucc) *
          (star (annihilationOperator i.succ) + annihilationOperator i.succ)) +
          b.boundarySign •
            ((star (annihilationOperator (Fin.last n)) - annihilationOperator (Fin.last n)) *
              (star (annihilationOperator 0) + annihilationOperator 0))) -
      (C.fieldRatio * C.exchangeEnergy) •
        (∑ i : Fin (n + 1), (1 - (2 : ℂ) •
          (star (annihilationOperator i) * annihilationOperator i))) := by
  simp only [quadraticHamiltonian, majoranaOperator_mul_skewMajorana,
    pauliX_eq_one_sub_two_smul]
  simp only [majoranaOperator_eq_star_add_annihilationOperator,
    skewMajorana_eq_star_sub_annihilationOperator]

end Physlib.CondensedMatter.TransverseFieldIsingChain
