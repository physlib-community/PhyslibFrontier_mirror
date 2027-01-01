/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer.InternalSymmetryAlgebra.Basic
public import PhyslibFrontier.QFT.MomentumSector.SectorMeanCharge
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
public import Mathlib.Algebra.Lie.Solvable
/-!

# Internal symmetries with zero trace on a mass shell

## i. Overview

An internal symmetry `Q` acts on the sharp states of each momentum `p` through
`sectorAction p Q` (Weinberg's `b(p)`). The internal symmetries whose action has zero trace on
every sector of a mass shell form a Lie ideal of the internal symmetry algebra. It contains every
commutator, since a commutator of two operators has zero trace. The identity generator is not in
it. So this ideal leaves out the part of the internal symmetry algebra that the mean charge
detects, and contains its semisimple part.

## ii. Key results

- `PairChannel.tracelessInternalSymmetryIdeal` : the internal symmetries with zero trace on every
  sector of a mass shell.
- `PairChannel.derivedSeries_le_tracelessInternalSymmetryIdeal` : the ideal contains every
  commutator of internal symmetries.
- `PairChannel.internalSymmetryAlgebraOne_notMem_tracelessInternalSymmetryIdeal` : the identity
  generator is not in the ideal.

## iii. Table of contents

- A. The ideal

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` and its abelian part
  [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Lorentz.Vector

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable (S : Module.End ℂ (H ⊗[ℂ] H)) (P : Fin 1 ⊕ Fin d → Module.End ℂ H)
variable (U : G →* (H ≃ₗ[ℂ] H)) (c : SpeedOfLight) (m : ℝ)

/-!

## A. The ideal

-/

/-- The internal symmetries whose action on the sharp states of every momentum of the mass shell
of mass `m` has zero trace. -/
def tracelessInternalSymmetryIdeal : LieIdeal ℂ (internalSymmetryAlgebra S P U) where
  carrier := {Q | ∀ p ∈ massShell c m,
    LinearMap.trace ℂ _ (sectorAction p (Q : translationCentralizer S P)) = 0}
  zero_mem' p _ := by simp
  add_mem' {Q R} hQ hR p hp := by
    simp only [Set.mem_ofPred_eq] at hQ hR
    rw [AddMemClass.coe_add, map_add, map_add, hQ p hp, hR p hp, add_zero]
  smul_mem' a Q hQ p hp := by
    simp only [Set.mem_ofPred_eq] at hQ
    rw [SetLike.val_smul, map_smul, map_smul, hQ p hp, smul_eq_mul, mul_zero]
  lie_mem {Q R} _ p _ := by
    rw [LieSubalgebra.coe_bracket, LieHom.map_lie, LinearMap.trace_lie]

variable {S P U c m} {Q : internalSymmetryAlgebra S P U}

lemma mem_tracelessInternalSymmetryIdeal_iff : Q ∈ tracelessInternalSymmetryIdeal S P U c m ↔
    ∀ p ∈ massShell c m,
      LinearMap.trace ℂ _ (sectorAction p (Q : translationCentralizer S P)) = 0 := Iff.rfl

/-- The commutator of two internal symmetries has zero trace on every sector of a mass shell. -/
lemma lie_mem_tracelessInternalSymmetryIdeal (Q R : internalSymmetryAlgebra S P U) :
    ⁅Q, R⁆ ∈ tracelessInternalSymmetryIdeal S P U c m := fun p _ => by
  rw [LieSubalgebra.coe_bracket, LieHom.map_lie, LinearMap.trace_lie]

/-- Every commutator of internal symmetries lies in the ideal of internal symmetries with zero
trace on a mass shell. -/
lemma derivedSeries_le_tracelessInternalSymmetryIdeal :
    LieAlgebra.derivedSeries ℂ (internalSymmetryAlgebra S P U) 1 ≤
      tracelessInternalSymmetryIdeal S P U c m := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
  exact fun Q _ R _ => lie_mem_tracelessInternalSymmetryIdeal Q R

/-- The identity generator does not have zero trace on the mass shell of a particle of positive
mass. -/
lemma internalSymmetryAlgebraOne_notMem_tracelessInternalSymmetryIdeal (hm : 0 < m)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0) :
    (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) ∉
      tracelessInternalSymmetryIdeal S P U c m := fun h1 => by
  have ht := h1 _ (restMomentum_mem_massShell hm)
  rw [trace_sectorAction_eq_zero_iff hr, sectorMeanCharge_one hr] at ht
  exact one_ne_zero ht

end PairChannel
