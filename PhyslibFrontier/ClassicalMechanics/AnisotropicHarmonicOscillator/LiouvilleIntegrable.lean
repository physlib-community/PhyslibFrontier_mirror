/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.Basic
public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.LiouvilleIntegrable.LevelSet
/-!

# Liouville integrability of the anisotropic harmonic oscillator

## i. Overview

The energies of the axes of an anisotropic harmonic oscillator are conserved quantities in
involution, one for each degree of freedom. They are independent at every state where each axis
has a positive energy. These states form an open dense domain of phase space, so the oscillator is
Liouville integrable there. Its Hamiltonian is the sum of the conserved quantities.

A level set fixes the energy of each axis, and so also the total energy. The converse fails when
there are several axes, since the same total energy can be shared between them in different ways.
The motion is therefore confined to a much smaller part of phase space than conservation of the
total energy alone would allow.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.liouvilleIntegrable` : the anisotropic
  harmonic oscillator is Liouville integrable, with the axis energies as conserved quantities.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.mem_liouvilleIntegrable_levelSet_iff` : the
  states of a level set are those where each axis has its prescribed positive energy.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.liouvilleIntegrable_levelSet_nonempty_iff` :
  a level set has a state on it exactly when every prescribed energy is positive.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.hamiltonian_eq_sum_of_mem_levelSet` : on a
  level set, the total energy is the sum of the prescribed energies of the axes.

## iii. Table of contents

- A. The domain
- B. Liouville integrability
- C. Level sets

## iv. References

* A. Torrielli, Lectures on Classical Integrability, Section 2.2 (the conserved quantities
  of the anisotropic oscillator, equation (2.17)).
  <https://ar5iv.labs.arxiv.org/html/1606.02946#S2.SS2>. [ref: torrielli2016integrability]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open InnerProductSpace
open scoped ContDiff

variable {ι : Type} (S : AnisotropicHarmonicOscillator ι)

/-!

## A. The domain

-/

/-- The states of the anisotropic harmonic oscillator where every axis has a positive energy. -/
def positiveEnergyDomain : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {x | ∀ i, 0 < S.axisEnergy i x.1 x.2}

lemma mem_positiveEnergyDomain_iff {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ S.positiveEnergyDomain ↔ ∀ i, 0 < S.axisEnergy i x.1 x.2 := Iff.rfl

lemma positiveEnergyDomain_eq_iInter : S.positiveEnergyDomain =
    ⋂ i, Function.uncurry (S.axisEnergy i) ⁻¹' Set.Ioi 0 := by
  ext x
  simp [mem_positiveEnergyDomain_iff, Function.uncurry_def]

variable [Fintype ι]

/-- The states where a given axis has a positive energy form an open set. -/
lemma isOpen_axisEnergy_pos (i : ι) :
    IsOpen (Function.uncurry (S.axisEnergy i) ⁻¹' Set.Ioi 0) :=
  isOpen_Ioi.preimage (S.contDiff_axisEnergy i (n := 0)).continuous

/-- Arbitrarily close to every state there is one where a given axis has a positive energy. -/
lemma dense_axisEnergy_pos (i : ι) :
    Dense (Function.uncurry (S.axisEnergy i) ⁻¹' Set.Ioi 0) := by
  classical
  let momentum : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have hsurjective : Function.Surjective momentum :=
    fun r => ⟨(EuclideanSpace.single i r, 0), by simp [momentum]⟩
  refine ((dense_compl_singleton (0 : ℝ)).preimage (momentum.isOpenMap hsurjective)).mono
    fun x hx => ?_
  exact (S.axisEnergy_nonneg i x.1 x.2).lt_of_ne'
    fun h => hx ((S.axisEnergy_eq_zero_iff i _ _).mp h).1

lemma isOpen_positiveEnergyDomain : IsOpen S.positiveEnergyDomain := by
  rw [positiveEnergyDomain_eq_iInter]
  exact isOpen_iInter_of_finite S.isOpen_axisEnergy_pos

/-- Arbitrarily close to every state there is one where all axes have a positive energy. -/
lemma dense_positiveEnergyDomain : Dense S.positiveEnergyDomain := by
  rw [positiveEnergyDomain_eq_iInter]
  exact dense_iInter_of_isOpen S.isOpen_axisEnergy_pos S.dense_axisEnergy_pos

/-!

## B. Liouville integrability

-/

/-- The energies of the axes are independent at a state where every axis has a positive energy. -/
lemma linearIndependent_gradient_axisEnergy {p q : EuclideanSpace ℝ ι}
    (h : (p, q) ∈ S.positiveEnergyDomain) : LinearIndependent ℝ
      (fun i => (gradient (fun p' => S.axisEnergy i p' q) p,
        gradient (fun q' => S.axisEnergy i p q') q)) := by
  classical
  simp only [(S.hasGradientAt_axisEnergy_momentum _ p q).gradient,
    (S.hasGradientAt_axisEnergy_position _ p q).gradient]
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  have hp : g i * (p i / S.m) = 0 := by
    simpa [Prod.fst_sum, Pi.single_apply] using congrArg (fun x => x.1 i) hg
  have hq : g i * (S.k i * q i) = 0 := by
    simpa [Prod.snd_sum, Pi.single_apply] using congrArg (fun x => x.2 i) hg
  by_contra hgi
  exact (h i).ne' ((S.axisEnergy_eq_zero_iff i p q).mpr
    ⟨by simpa [hgi] using hp, by simpa [hgi] using hq⟩)

/-- The anisotropic harmonic oscillator is Liouville integrable where every axis has a positive
energy, with the energies of the axes as the conserved quantities. -/
noncomputable def liouvilleIntegrable :
    LiouvilleIntegrableOn S.hamiltonian S.positiveEnergyDomain where
  isOpen_domain := S.isOpen_positiveEnergyDomain
  dense_domain := S.dense_positiveEnergyDomain
  contDiffOn_hamiltonian := S.contDiff_hamiltonian.contDiffOn
  conservedQuantity := S.axisEnergy
  contDiffOn_conservedQuantity i := (S.contDiff_axisEnergy i).contDiffOn
  poissonBracket_conservedQuantity_hamiltonian i p q _ :=
    S.poissonBracket_axisEnergy_hamiltonian i p q
  poissonBracket_conservedQuantity_conservedQuantity i j p q _ :=
    S.poissonBracket_axisEnergy_axisEnergy i j p q
  linearIndependent_gradient_conservedQuantity _ _ h := S.linearIndependent_gradient_axisEnergy h

/-- The conserved quantities of the anisotropic harmonic oscillator are the energies of its
axes. -/
@[simp]
lemma liouvilleIntegrable_conservedQuantity :
    S.liouvilleIntegrable.conservedQuantity = S.axisEnergy := rfl

/-!

## C. Level sets

-/

/-- A state is on a level set exactly when the energy of each axis has its prescribed value and
these values are positive. -/
lemma mem_liouvilleIntegrable_levelSet_iff {c : ι → ℝ}
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ S.liouvilleIntegrable.levelSet c ↔ ∀ i, 0 < c i ∧ S.axisEnergy i x.1 x.2 = c i := by
  rw [LiouvilleIntegrableOn.mem_levelSet_iff, mem_positiveEnergyDomain_iff, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [liouvilleIntegrable_conservedQuantity]
  exact ⟨fun h => ⟨h.2 ▸ h.1, h.2⟩, fun h => ⟨h.2.symm ▸ h.1, h.2⟩⟩

/-- A level set of the anisotropic harmonic oscillator has a state on it exactly when the
prescribed energy of every axis is positive. -/
lemma liouvilleIntegrable_levelSet_nonempty_iff (c : ι → ℝ) :
    (S.liouvilleIntegrable.levelSet c).Nonempty ↔ ∀ i, 0 < c i := by
  refine ⟨fun ⟨_, hx⟩ i => (S.mem_liouvilleIntegrable_levelSet_iff.mp hx i).1, fun hc => ?_⟩
  refine ⟨(WithLp.toLp 2 fun i => √(2 * S.m * c i), 0),
    S.mem_liouvilleIntegrable_levelSet_iff.mpr fun i => ⟨hc i, ?_⟩⟩
  have := S.m_ne_zero
  simp only [axisEnergy_eq, PiLp.zero_apply, Real.sq_sqrt (S.two_mul_m_mul_pos (hc i)).le]
  field_simp
  ring

/-- On a level set, the total energy is the sum of the prescribed energies of the axes. -/
lemma hamiltonian_eq_sum_of_mem_levelSet {c : ι → ℝ} {p q : EuclideanSpace ℝ ι}
    (h : (p, q) ∈ S.liouvilleIntegrable.levelSet c) : S.hamiltonian p q = ∑ i, c i := by
  rw [hamiltonian_eq_sum_axisEnergy]
  exact Finset.sum_congr rfl fun i _ => (S.mem_liouvilleIntegrable_levelSet_iff.mp h i).2

end ClassicalMechanics.AnisotropicHarmonicOscillator
