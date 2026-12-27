/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.BoundaryConditionMonotonicity
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.LocalObservables
public import Mathlib.Topology.Order.MonotoneConvergence
/-!

# The thermodynamic limit of expectation values

## i. Overview

The thermodynamic limit lets a finite region grow until it covers the whole lattice. A local
observable depends on the spins of finitely many sites. It is bounded and is a difference of two
increasing local observables. In a ferromagnet with a constant boundary condition, the expectation
value of an increasing observable is monotone in the region. So the expectation value of a local
observable has a limit as the region grows.

## ii. Key results

- `IsingModel.exists_tendsto_expectationValue` : with a constant boundary condition, the
  expectation value of a local observable converges as the region grows.

## iii. Table of contents

- A. Convergence as the region grows

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Proposition 4.14](https://arxiv.org/html/math/9905031#S4.Thmthm14) (convergence).
  [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open IsingSpin Filter Topology

variable {V : Type} [DecidableEq V] {I : IsingModel V} (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. Convergence as the region grows -/

/-- In a ferromagnet with all boundary spins equal to `s`, the expectation value of a local
observable `f` has a limit as the region grows. -/
lemma exists_tendsto_expectationValue (hJ : 0 ≤ I.coupling) (s : IsingSpin)
    (f : localObservables V) : ∃ m, Tendsto
    (fun Λ : Finset V => I.expectationValue Λ (fun _ => s) kB T f.1) atTop (𝓝 m) := by
  have hup (f : localObservables V) : ∃ m, Tendsto
      (fun Λ : Finset V => I.expectationValue Λ (fun _ => up) kB T f.1) atTop (𝓝 m) := by
    have hinc (g : localObservables V) (hg : Monotone g.1) : ∃ m, Tendsto
        (fun Λ : Finset V => I.expectationValue Λ (fun _ => up) kB T g.1) atTop (𝓝 m) := by
      obtain ⟨C, hC⟩ := exists_abs_le_of_mem_localObservables g.2
      exact ⟨_, tendsto_atTop_ciInf (antitone_expectationValue_up kB T hJ hg)
        ⟨-C, Set.forall_mem_range.2 fun Λ =>
          (abs_le.1 (I.abs_expectationValue_le Λ _ kB T hC)).1⟩⟩
    obtain ⟨g, h, hg, hh, rfl⟩ := exists_monotone_sub_monotone f
    obtain ⟨a, ha⟩ := hinc g hg
    obtain ⟨b, hb⟩ := hinc h hh
    exact ⟨a - b, by simpa only [AddSubgroupClass.coe_sub, map_sub] using ha.sub hb⟩
  cases s
  · exact hup f
  · obtain ⟨m, hm⟩ := hup ⟨_, comp_neg_mem_localObservables f.2⟩
    exact ⟨m, hm.congr fun Λ => (I.expectationValue_neg Λ (fun _ => up) kB T f.1).symm⟩

end IsingModel

end Physlib.CondensedMatter
