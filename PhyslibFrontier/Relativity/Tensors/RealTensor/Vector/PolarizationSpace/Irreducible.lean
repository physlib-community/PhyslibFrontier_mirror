/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SL2C.Cover
public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Irreducible
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexTransport
/-!

# Frame independence of polarization irreducibility

## i. Overview

Whether polarizations split into invariant subspaces can depend on the choice of real
or complex amplitudes. For either choice, irreducibility is independent of the momentum
within a restricted Lorentz orbit. This allows the question to be settled at a single
reference momentum for each particle species.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.isIrreducible_littleGroupRep_iff_of_mem_orbit` :
  frame independence for real polarizations.
- `Lorentz.Vector.PolarizationSpace.isIrreducible_complexLittleGroupRep_iff_of_mem_orbit` :
  frame independence for complex polarizations.

## iii. Table of contents

- A. Changing inertial frame
- B. Reduction to a reference momentum

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits and little groups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C LorentzGroup

variable {k p : Vector 3}

/-!

## A. Changing inertial frame

-/

/-- A restricted Lorentz transformation preserves irreducibility of the real
polarization representation. -/
lemma isIrreducible_littleGroupRep_toLorentzGroup_smul_iff (A : SL(2, ℂ)) :
    (littleGroupRep (toLorentzGroup A • k)).IsIrreducible ↔
      (littleGroupRep k).IsIrreducible := by
  rw [← Representation.isIrreducible_comp_iff_of_surjective _
      (f := (littleGroupConj A k).toMonoidHom) (littleGroupConj A k).surjective,
    ← (transportEquiv A k).isIrreducible_iff]

/-- A restricted Lorentz transformation preserves irreducibility of the complex
polarization representation. -/
lemma isIrreducible_complexLittleGroupRep_toLorentzGroup_smul_iff (A : SL(2, ℂ)) :
    (complexLittleGroupRep (toLorentzGroup A • k)).IsIrreducible ↔
      (complexLittleGroupRep k).IsIrreducible := by
  rw [← Representation.isIrreducible_comp_iff_of_surjective _
      (f := (littleGroupConj A k).toMonoidHom) (littleGroupConj A k).surjective,
    ← (complexTransport A k).isIrreducible_iff]

/-!

## B. Reduction to a reference momentum

-/

/-- Irreducibility of the real polarization representation is constant on a momentum orbit. -/
lemma isIrreducible_littleGroupRep_iff_of_mem_orbit
    (hp : p ∈ MulAction.orbit (restricted 3) k) :
    (littleGroupRep p).IsIrreducible ↔ (littleGroupRep k).IsIrreducible := by
  rw [MulAction.mem_orbit_iff] at hp
  obtain ⟨Λ, rfl⟩ := hp
  obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
  rw [Subgroup.smul_def, coe_toRestrictedLorentzGroup,
    isIrreducible_littleGroupRep_toLorentzGroup_smul_iff]

/-- Irreducibility of the complex polarization representation is constant on a momentum orbit. -/
lemma isIrreducible_complexLittleGroupRep_iff_of_mem_orbit
    (hp : p ∈ MulAction.orbit (restricted 3) k) :
    (complexLittleGroupRep p).IsIrreducible ↔ (complexLittleGroupRep k).IsIrreducible := by
  rw [MulAction.mem_orbit_iff] at hp
  obtain ⟨Λ, rfl⟩ := hp
  obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
  rw [Subgroup.smul_def, coe_toRestrictedLorentzGroup,
    isIrreducible_complexLittleGroupRep_toLorentzGroup_smul_iff]

end Lorentz.Vector.PolarizationSpace
