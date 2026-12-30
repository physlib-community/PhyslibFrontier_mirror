/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.HilbertSpaces.FermionicFockSpace.JordanWignerSign

/-!
# Regional spin parity eigenvalues

## i. Overview

A configuration has negative parity in a region precisely when the region contains
an odd number of spins pointing along negative x.

## ii. Key results

- `spinParitySign_symmDiff` describes the parity change under a single spin flip.

## iii. Table of contents

- A. Regional parity eigenvalues

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eq. (27), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=10>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

variable {n : ℕ}

/-! ## A. Regional parity eigenvalues -/

/-- The parity eigenvalue in region `R` for the occupation configuration `S`. -/
def spinParitySign (R S : Finset (Fin n)) : ℂ := (-1) ^ (S ∩ R).card

lemma spinParitySign_eq (R S : Finset (Fin n)) :
    spinParitySign R S = (-1 : ℂ) ^ (S ∩ R).card := rfl

open scoped symmDiff

/-- Flipping a spin inside a region reverses its parity eigenvalue. -/
lemma spinParitySign_symmDiff {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R)
    (S : Finset (Fin n)) :
    spinParitySign R (S ∆ {i}) = -spinParitySign R S := by
  simp only [spinParitySign_eq]
  by_cases h : i ∈ S
  · have e : S ∩ R = insert i ((S ∆ {i}) ∩ R) := by
      ext; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_symmDiff,
        Finset.mem_singleton]; grind
    rw [e, Finset.card_insert_of_notMem (by simp [Finset.mem_symmDiff, h]), pow_succ]
    ring
  · have e : (S ∆ {i}) ∩ R = insert i (S ∩ R) := by
      ext; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_symmDiff,
        Finset.mem_singleton]; grind
    rw [e, Finset.card_insert_of_notMem (by simp [h]), pow_succ]
    ring

end Physlib.CondensedMatter.TransverseFieldIsingChain
