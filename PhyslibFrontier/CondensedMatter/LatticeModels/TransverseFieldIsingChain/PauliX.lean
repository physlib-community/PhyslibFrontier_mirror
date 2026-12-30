/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.SpinParity

/-!
# Transverse Pauli spins

## i. Overview

Identify the product basis of the chain with occupation states. A site is occupied
when its spin points along negative x. Thus the transverse Pauli matrix measures
local parity.

## ii. Key results

- `pauliX_apply` gives the transverse spin eigenvalue in each configuration.

## iii. Table of contents

- A. Transverse Pauli operator

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eq. (27), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=10>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace
open scoped symmDiff

variable {n : ℕ}

/-! ## A. Transverse Pauli operator -/

/-- The transverse Pauli operator measures the parity of a single site. -/
def pauliX (i : Fin n) := spinParity {i}

lemma pauliX_apply (i : Fin n) (ψ : FermionicFockSpace (Fin n)) (S : Finset (Fin n)) :
    pauliX i ψ S = (if i ∈ S then -1 else 1) * ψ S := by
  by_cases hi : i ∈ S
  · simp [pauliX, spinParity_apply, spinParitySign_eq, hi]
  · have h : S ∩ {i} = ∅ := by ext; simp; grind
    simp [pauliX, spinParity_apply, spinParitySign_eq, h, hi]

lemma spinParity_commute_pauliX (R : Finset (Fin n)) (i : Fin n) :
    Commute (spinParity R) (pauliX i) := by
  show spinParity R * pauliX i = pauliX i * spinParity R
  ext ψ S
  simp [spinParity_apply, pauliX_apply]

lemma pauliX_commute_majoranaOperator {i j : Fin n} (h : i ≠ j) :
    Commute (pauliX i) (majoranaOperator j) := by
  show pauliX i * majoranaOperator j = majoranaOperator j * pauliX i
  ext ψ S
  simp [pauliX_apply, majoranaOperator_apply, Finset.mem_symmDiff, h]

end Physlib.CondensedMatter.TransverseFieldIsingChain
