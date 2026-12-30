/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.Momentum

/-!
# Fermion momentum grid in the transverse-field Ising chain

## i. Overview

Each mode contributes a distinct momentum to the finite ring grid.

## ii. Key results

- `FermionBoundary.card_momentumGrid` counts the distinct momenta.

## iii. Table of contents

- A. Momentum grid

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

variable (b : FermionBoundary) (n : ℕ)

/-! ## A. Momentum grid -/

/-- The full set of fermion momenta for a ring of `n + 1` sites. -/
def momentumGrid : Finset ℝ := Finset.univ.image (b.momentum n)

lemma mem_momentumGrid {k : ℝ} : k ∈ b.momentumGrid n ↔ ∃ j, b.momentum n j = k := by
  simp [momentumGrid]

lemma momentum_mem_momentumGrid (j : Fin (n + 1)) : b.momentum n j ∈ b.momentumGrid n :=
  (b.mem_momentumGrid n).mpr ⟨j, rfl⟩

lemma momentumGrid_nonempty : (b.momentumGrid n).Nonempty :=
  ⟨_, b.momentum_mem_momentumGrid n 0⟩

/-- There is one distinct fermion momentum per site. -/
lemma card_momentumGrid : (b.momentumGrid n).card = n + 1 := by
  rw [momentumGrid, Finset.card_image_of_injective _ (b.strictMono_momentum n).injective]
  simp

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
