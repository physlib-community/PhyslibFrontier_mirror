/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.CircularPolarization
/-!

# Circular basis for photon polarizations

## i. Overview

Take a photon moving along the z axis. We use the two circular polarizations in order
of decreasing helicity as a complex basis of the physical polarization space.
The basis vectors are not normalized. The x polarization is half their sum.
The y polarization is half their difference divided by the imaginary unit.
The lifted little group acts diagonally in this basis.

## ii. Key results

- `Lorentz.Vector.circularBasis` : the basis of helicities plus and minus one.
- `Lorentz.Vector.circularBasis_equivFun_symm_apply` : reconstruction from helicity amplitudes.
- `Lorentz.Vector.complexLittleGroupRep_circularBasis_equivFun_symm` : the diagonal action.

## iii. Table of contents

- A. Circular polarization coordinates
- B. The little group in circular coordinates

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace TensorProduct Complex

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Circular polarization coordinates

-/

/-- The circular polarization basis for a photon moving along the z axis, with positive
helicity first. -/
noncomputable def circularBasis (c : SpeedOfLight) (hE : E ≠ 0) :
    Module.Basis (Fin 2) ℂ (ℂ ⊗[ℝ] PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :=
  Module.Basis.mk (linearIndependent_circularPolarization hE)
    (span_range_circularPolarization hE).ge

variable (hE : E ≠ 0)

@[simp]
lemma circularBasis_zero : circularBasis c hE 0 = circularPolarization c E 1 := by
  simp [circularBasis]

@[simp]
lemma circularBasis_one : circularBasis c hE 1 = circularPolarization c E (-1) := by
  simp [circularBasis]

/-- The helicity amplitudes give the coefficients of the two circular polarizations. -/
lemma circularBasis_equivFun_symm_apply (v : Fin 2 → ℂ) :
    (circularBasis c hE).equivFun.symm v =
      v 0 • circularPolarization c E 1 + v 1 • circularPolarization c E (-1) := by
  simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]

/-- A linear polarization along x has equal amplitudes for the two helicities. -/
lemma circularBasis_equivFun_one_tmul_linearPolarization_zero :
    (circularBasis c hE).equivFun ((1 : ℂ) ⊗ₜ linearPolarization c E 0) = ![1/2, 1/2] := by
  rw [← LinearEquiv.eq_symm_apply, circularBasis_equivFun_symm_apply]
  simp [circularPolarization_eq, neg_tmul]
  module

/-- A linear polarization along y has opposite amplitudes for the two helicities. -/
lemma circularBasis_equivFun_one_tmul_linearPolarization_one :
    (circularBasis c hE).equivFun ((1 : ℂ) ⊗ₜ linearPolarization c E 1) = ![-I/2, I/2] := by
  rw [← LinearEquiv.eq_symm_apply, circularBasis_equivFun_symm_apply]
  simp [circularPolarization_eq, smul_tmul', _root_.smul_add]
  rw [add_add_add_comm, ← add_tmul, ← add_tmul]
  simp [div_mul_eq_mul_div, I_mul_I]
  norm_num [neg_div]

/-!

## B. The little group in circular coordinates

-/

variable (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
  toRestrictedLorentzGroup)

/-- A little-group transformation acts separately on the two helicity amplitudes. -/
lemma complexLittleGroupRep_circularBasis_equivFun_symm (v : Fin 2 → ℂ) :
    complexLittleGroupRep (masslessMomentum c E (2 : Fin 3)) A
        ((circularBasis c hE).equivFun.symm v) =
      (circularBasis c hE).equivFun.symm
        ![helicityRepresentation c hE (-2) A (v 0), helicityRepresentation c hE 2 A (v 1)] := by
  rw [circularBasis_equivFun_symm_apply, map_add,
    complexLittleGroupRep_smul_circularPolarization hE,
    complexLittleGroupRep_smul_circularPolarization hE, circularBasis_equivFun_symm_apply]
  norm_num [neg_div]

end Vector

end Lorentz
