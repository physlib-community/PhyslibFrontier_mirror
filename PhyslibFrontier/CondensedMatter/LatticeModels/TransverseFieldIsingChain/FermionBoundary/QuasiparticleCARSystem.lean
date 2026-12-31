/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.QuasiparticleOccupation
public import PhyslibFrontier.QuantumMechanics.CARSystem.OfAnnihilation

/-!
# Quasi-free quasiparticle states of the transverse-field Ising chain

## i. Overview

For a fixed fermion boundary condition the Bogoliubov operators define Majorana fields
on the chain's Fock space. A state with definite quasiparticle occupations satisfies
Wick's rule for these fields. No parity constraint is imposed here.

## ii. Key results

- `isQuasiFree_of_quasiparticleOccupation` determines correlations from the occupied modes.

## iii. Table of contents

- A. Quasiparticle fields and occupation states

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Bogoliubov transformation, https://arxiv.org/pdf/2009.09208#page=14.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics
open scoped ComplexConjugate

/-! ## A. Quasiparticle fields and occupation states -/

variable (C : TransverseFieldIsingChain) (b : FermionBoundary)

/-- The Majorana fields of the Bogoliubov quasiparticles for fermion boundary condition `b`
on a chain of length `n + 1`. -/
def quasiparticleCARSystem (n : ℕ) : CARSystem (innerₗ (EuclideanSpace ℂ (Fin (n + 1))))
    (FermionicFockSpace (Fin (n + 1)) →L[ℂ] FermionicFockSpace (Fin (n + 1))) :=
  CARSystem.ofAnnihilation (C.bogoliubovAnnihilationOperator b)
    (C.bogoliubovAnnihilationOperator_anticommutation b)
    (C.bogoliubovAnnihilationOperator_star_anticommutation b)

/-- A normalized state with definite quasiparticle occupations is quasi-free with the
vacuum contraction conjugated on occupied quasiparticle modes. -/
lemma isQuasiFree_of_quasiparticleOccupation {n : ℕ} {Ψ : FermionicFockSpace (Fin (n + 1))}
    (S : Finset (Fin (n + 1))) (h : ‖Ψ‖ = 1)
    (hn : ∀ k, C.quasiparticleOccupation b k Ψ = if k ∈ S then Ψ else 0) :
    (C.quasiparticleCARSystem b n).IsQuasiFree Ψ ∧ ∀ x y,
      (C.quasiparticleCARSystem b n).twoPointFunction Ψ x y =
        ∑ k, if k ∈ S then x k * conj (y k) else y k * conj (x k) :=
  CARSystem.isQuasiFree_ofAnnihilation_of_occupation (C.bogoliubovAnnihilationOperator b)
    (C.bogoliubovAnnihilationOperator_anticommutation b)
    (C.bogoliubovAnnihilationOperator_star_anticommutation b) S h hn

end Physlib.CondensedMatter.TransverseFieldIsingChain
