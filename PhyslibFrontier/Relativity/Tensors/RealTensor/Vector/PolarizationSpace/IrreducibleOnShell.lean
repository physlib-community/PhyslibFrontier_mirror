/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Irreducible

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.PolarizationIrrep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.PolarizationIrreducible
/-!

# Polarization representations on the mass shells

## i. Overview

At nonzero lightlike momentum the real photon polarization plane has no invariant line.
With complex amplitudes the two photon helicities give invariant lines. In contrast,
the three complex polarizations of a massive vector particle form a single irreducible
spin-one representation. These conclusions hold on both energy branches.

## ii. Key results

- `Lorentz.Vector.isIrreducible_littleGroupRep_and_not_isIrreducible_complexLittleGroupRep` :
  real irreducibility and complex reducibility hold at nonzero lightlike momentum.
- `Lorentz.Vector.isIrreducible_complexLittleGroupRep_of_minkowskiProduct_self_pos` :
  the spin-one polarizations remain irreducible at any timelike momentum.

## iii. Table of contents

- A. Both branches of the light cone
- B. Moving massive particles

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace

/-!

## A. Both branches of the light cone

-/

/-- At every nonzero lightlike momentum the polarization representation is irreducible
over the reals and is reducible over the complex numbers. -/
lemma isIrreducible_littleGroupRep_and_not_isIrreducible_complexLittleGroupRep
    {p : Vector 3} (hp : ⟪p, p⟫ₘ = 0) (hne : p ≠ 0) :
    (littleGroupRep p).IsIrreducible ∧ ¬ (complexLittleGroupRep p).IsIrreducible := by
  obtain ⟨e, he, ho⟩ : ∃ e : ℝ, e ≠ 0 ∧ p ∈ MulAction.orbit (restricted 3)
      (masslessMomentum default e 2) := by
    rcases (minkowskiProduct_self_eq_zero_iff default).mp hp with h | h | h
    · exact ⟨1, one_ne_zero, massShell_zero_eq_orbit_masslessMomentum one_pos ▸ h⟩
    · rw [← orbit_neg_masslessMomentum one_pos, masslessMomentum_eq_smul, ← _root_.neg_smul,
        ← neg_div, ← masslessMomentum_eq_smul] at h
      exact ⟨-1, neg_ne_zero.mpr one_ne_zero, h⟩
    · rw [MulAction.mem_orbit_iff] at h
      obtain ⟨Λ, rfl⟩ := h
      exact (hne (_root_.smul_zero Λ)).elim
  rw [isIrreducible_littleGroupRep_iff_of_mem_orbit ho,
    isIrreducible_complexLittleGroupRep_iff_of_mem_orbit ho]
  exact ⟨isIrreducible_littleGroupRep_masslessMomentum he,
    not_isIrreducible_complexLittleGroupRep_masslessMomentum he⟩

/-!

## B. Moving massive particles

-/

/-- The complex polarizations of a massive vector particle form an irreducible representation
at every timelike four-momentum on either energy branch. -/
lemma isIrreducible_complexLittleGroupRep_of_minkowskiProduct_self_pos {p : Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) : (complexLittleGroupRep p).IsIrreducible := by
  obtain ⟨a, ⟨ha, h | h⟩, _⟩ := (minkowskiProduct_self_pos_iff default).mp hp
  · rw [massShell_eq_orbit_restMomentum ha] at h
    exact (isIrreducible_complexLittleGroupRep_iff_of_mem_orbit h).mpr
      (isIrreducible_complexLittleGroupRep_restMomentum ha.ne')
  · rw [← orbit_neg_restMomentum ha, restMomentum_eq_smul_basis, ← _root_.neg_smul, ← neg_mul,
      ← restMomentum_eq_smul_basis] at h
    exact (isIrreducible_complexLittleGroupRep_iff_of_mem_orbit h).mpr
      (isIrreducible_complexLittleGroupRep_restMomentum (neg_ne_zero.mpr ha.ne'))

end Vector

end Lorentz
