/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Dispersion.Gap
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Minimum quasiparticle energy on finite momentum grids

## i. Overview

A finite chain need not admit zero momentum. Consider a nonnegative field ratio.
If a sequence of allowed momenta tends
to zero, the minimum quasiparticle energy on the grids approaches the bulk quasiparticle gap.

## ii. Key results

- `TransverseFieldIsingChain.tendsto_minimumQuasiparticleEnergy` proves this conditional limit.

## iii. Table of contents

- A. Finite momentum grids

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), background on periodic and antiperiodic momentum grids,
  <https://arxiv.org/pdf/2009.09208#page=12> and <https://arxiv.org/pdf/2009.09208#page=13>.
  The conditional limit here applies to arbitrary nonempty finite grids.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Filter Topology

variable (C : TransverseFieldIsingChain)

/-! ## A. Finite momentum grids -/

/-- Lowest single-quasiparticle energy on a nonempty finite momentum grid. -/
def minimumQuasiparticleEnergy (s : Finset ℝ) (hs : s.Nonempty) : ℝ := s.inf' hs C.dispersion

/-- For nonnegative field ratio the minimum quasiparticle energy tends to the bulk gap
if one can choose a sequence of allowed momenta tending to zero, one from each grid. -/
lemma tendsto_minimumQuasiparticleEnergy (hg : 0 ≤ C.fieldRatio)
    (s : ℕ → Finset ℝ) (k : ℕ → ℝ) (hk : ∀ n, k n ∈ s n)
    (hlim : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun n => C.minimumQuasiparticleEnergy (s n) ⟨k n, hk n⟩) atTop (𝓝 C.gap) := by
  rw [C.gap_eq_dispersion_zero hg]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (C.continuous_dispersion.continuousAt.tendsto.comp hlim)
    (fun n => Finset.le_inf' _ _ fun p _ => C.dispersion_zero_le hg p)
    (fun n => Finset.inf'_le _ (hk n))

end Physlib.CondensedMatter.TransverseFieldIsingChain
