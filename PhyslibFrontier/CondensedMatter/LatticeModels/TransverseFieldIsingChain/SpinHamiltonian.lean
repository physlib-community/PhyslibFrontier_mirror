/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.PauliX
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.PauliZ

/-!
# Periodic transverse-field Ising Hamiltonian

## i. Overview

We separate the closing bond from the internal bonds to keep track of the cut
in the Jordan–Wigner transformation.

## ii. Key results

- `spinParity_commute_spinHamiltonian` gives the conserved parity.

## iii. Table of contents

- A. Periodic spin Hamiltonian

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (36) and (37), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=12>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace

/-! ## A. Periodic spin Hamiltonian -/

variable (C : TransverseFieldIsingChain) (n : ℕ)

/-- The periodic transverse-field Ising Hamiltonian with one outgoing bond per site. -/
def spinHamiltonian :=
  (-C.exchangeEnergy : ℝ) •
    ((∑ i : Fin n, pauliZ i.castSucc * pauliZ i.succ) + pauliZ (Fin.last n) * pauliZ 0) -
  (C.fieldRatio * C.exchangeEnergy) • (∑ i : Fin (n + 1), pauliX i)

/-- The periodic Ising Hamiltonian conserves total transverse spin parity. -/
lemma spinParity_commute_spinHamiltonian :
    Commute (spinParity Finset.univ) (C.spinHamiltonian n) := by
  exact ((Commute.add_right (Commute.sum_right _ _ _ fun i _ =>
       spinParity_commute_pauliZ_mul_pauliZ _ _)
    (spinParity_commute_pauliZ_mul_pauliZ _ _)).smul_right _).sub_right
    ((Commute.sum_right _ _ _ fun i _ => spinParity_commute_pauliX _ i).smul_right _)

/-- The periodic transverse-field Ising Hamiltonian is self-adjoint. -/
@[simp]
lemma star_spinHamiltonian : star (C.spinHamiltonian n) = C.spinHamiltonian n := by
  have h (i j : Fin (n + 1)) : star (pauliZ i * pauliZ j) = pauliZ i * pauliZ j := by
    rw [star_mul, star_pauliZ, star_pauliZ, (pauliZ_commute j i).eq]
  simp only [spinHamiltonian, star_sub, star_smul, star_trivial, star_add, star_sum, h,
    pauliX, star_spinParity]

end Physlib.CondensedMatter.TransverseFieldIsingChain
