/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.MomentumGrid
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Dispersion.MinimumQuasiparticleEnergy

/-!
# Quasiparticle minima for both fermion boundary conditions

## i. Overview

At nonnegative field ratio the periodic grid already reaches the bulk band edge.
The antiperiodic grid misses zero momentum. Its lowest mode approaches the same
band edge in the thermodynamic limit. These are single-particle minima before
any parity restriction on many-body states.

## ii. Key results

- `minimumQuasiparticleEnergy_antiperiodic` identifies the lowest antiperiodic energy.
- `tendsto_minimumQuasiparticleEnergy_momentumGrid` gives the common bulk limit.

## iii. Table of contents

- A. Finite rings
- B. Thermodynamic limit

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>, and Eq. (80),
  <https://arxiv.org/pdf/2009.09208#page=21>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real FermionBoundary Filter Topology

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) (n : ℕ)

/-! ## A. Finite rings -/

/-- For nonnegative field ratio, the smallest nonnegative allowed momentum on a periodic
or antiperiodic ring minimizes the quasiparticle energy. -/
lemma dispersion_momentum_zero_le (hg : 0 ≤ C.fieldRatio) (j : Fin (n + 1)) :
    C.dispersion (b.momentum n 0) ≤ C.dispersion (b.momentum n j) := by
  rw [dispersion_eq_mul_sqrt_sub, dispersion_eq_mul_sqrt_sub]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (b.cos_momentum_le n j) (by positivity)) _))
    (mul_nonneg zero_le_two C.exchangeEnergy_pos.le)

lemma minimumQuasiparticleEnergy_momentumGrid (hg : 0 ≤ C.fieldRatio) :
    C.minimumQuasiparticleEnergy (b.momentumGrid n) (b.momentumGrid_nonempty n) =
      C.dispersion (b.momentum n 0) := by
  refine le_antisymm (Finset.inf'_le _ (b.momentum_mem_momentumGrid n 0)) ?_
  refine Finset.le_inf' _ _ fun k hk => ?_
  obtain ⟨j, rfl⟩ := (b.mem_momentumGrid n).mp hk
  exact C.dispersion_momentum_zero_le b n hg j

/-- For nonnegative field ratio the minimum periodic quasiparticle energy
equals the bulk gap at every size. -/
lemma minimumQuasiparticleEnergy_periodic (hg : 0 ≤ C.fieldRatio) :
    C.minimumQuasiparticleEnergy (periodic.momentumGrid n) (periodic.momentumGrid_nonempty n) =
      C.gap := by
  rw [minimumQuasiparticleEnergy_momentumGrid _ _ _ hg, periodic_momentum_zero,
    gap_eq_dispersion_zero _ hg]

/-- For nonnegative field ratio the minimum antiperiodic quasiparticle energy
occurs half a grid step from zero. -/
lemma minimumQuasiparticleEnergy_antiperiodic (hg : 0 ≤ C.fieldRatio) :
    C.minimumQuasiparticleEnergy (antiperiodic.momentumGrid n)
      (antiperiodic.momentumGrid_nonempty n) = C.dispersion (π / (n + 1 : ℝ)) := by
  rw [minimumQuasiparticleEnergy_momentumGrid _ _ _ hg, antiperiodic_momentum_zero]

/-- At positive field ratio the minimum antiperiodic quasiparticle energy
lies strictly above the bulk gap. -/
lemma gap_lt_minimumQuasiparticleEnergy_antiperiodic (hg : 0 < C.fieldRatio) :
    C.gap < C.minimumQuasiparticleEnergy (antiperiodic.momentumGrid n)
      (antiperiodic.momentumGrid_nonempty n) := by
  have hπ : π / (n + 1 : ℝ) ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hc : cos (π / (n + 1 : ℝ)) < cos 0 :=
    strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨by positivity, hπ⟩ (by positivity)
  rw [gap_eq_dispersion_zero _ hg.le, minimumQuasiparticleEnergy_antiperiodic _ _ hg.le,
    dispersion_eq_mul_sqrt_sub, dispersion_eq_mul_sqrt_sub]
  apply mul_lt_mul_of_pos_left _ (mul_pos two_pos C.exchangeEnergy_pos)
  apply sqrt_lt_sqrt
  · rw [cos_zero]
    nlinarith [sq_nonneg (1 - C.fieldRatio)]
  · exact sub_lt_sub_left (mul_lt_mul_of_pos_left hc (by positivity)) _

/-! ## B. Thermodynamic limit -/

/-- At nonnegative field ratio the minimum quasiparticle energy on periodic and
antiperiodic grids approaches the bulk gap as the ring grows. -/
lemma tendsto_minimumQuasiparticleEnergy_momentumGrid (hg : 0 ≤ C.fieldRatio) :
    Tendsto (fun n => C.minimumQuasiparticleEnergy (b.momentumGrid n)
      (b.momentumGrid_nonempty n)) atTop (𝓝 C.gap) :=
  C.tendsto_minimumQuasiparticleEnergy hg b.momentumGrid (fun n => b.momentum n 0)
    (fun n => b.momentum_mem_momentumGrid n 0) b.tendsto_momentum_zero

end Physlib.CondensedMatter.TransverseFieldIsingChain
