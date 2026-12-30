/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.CircularBasis
/-!

# Photon polarizations as a pair of helicity representations

## i. Overview

Consider the lifted little group of a photon moving along the z axis.
The physical polarizations are complex transverse vectors modulo gauge modes.
Their two circular amplitudes transform independently. We identify the action on
polarizations with the product of the two helicity representations.

The first amplitude has helicity plus one and the second has helicity minus one.
The integer label of `Lorentz.Vector.helicityRepresentation` is minus twice the helicity.
A nonzero polarization transforms by a single helicity character exactly when it lies
on the corresponding circular polarization line.

## ii. Key results

- `Lorentz.Vector.photonHelicityEquiv` : the equivalence from pairs of amplitudes to physical
  polarizations.
- `Lorentz.Vector.photonHelicityEquiv_symm_complexLittleGroupRep_apply` : the little-group
  action on the amplitudes.
- `Lorentz.Vector.forall_complexLittleGroupRep_eq_smul_iff` : classification of the nonzero
  polarizations of definite helicity.

## iii. Table of contents

- A. From amplitudes to polarizations
- B. Polarizations of definite helicity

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

## A. From amplitudes to polarizations

-/

/-- The little-group equivalence sending the amplitudes of helicity plus and minus one
respectively to the corresponding complex photon polarization. -/
noncomputable def photonHelicityEquiv (c : SpeedOfLight) (hE : E ≠ 0) :
    ((helicityRepresentation c hE (-2)).prod (helicityRepresentation c hE 2)).Equiv
      (complexLittleGroupRep (masslessMomentum c E (2 : Fin 3))) :=
  Representation.Equiv.mk ((LinearEquiv.finTwoArrow ℂ ℂ).symm.trans
    (circularBasis c hE).equivFun.symm) (fun A => LinearMap.ext fun v => by
      exact (complexLittleGroupRep_circularBasis_equivFun_symm hE A ![v.1, v.2]).symm)

variable (hE : E ≠ 0)

/-- Each helicity amplitude multiplies its own circular polarization. -/
lemma photonHelicityEquiv_apply (v : ℂ × ℂ) :
    photonHelicityEquiv c hE v =
      v.1 • circularPolarization c E 1 + v.2 • circularPolarization c E (-1) :=
  circularBasis_equivFun_symm_apply hE ![v.1, v.2]

variable (u : ℂ ⊗[ℝ] PolarizationSpace (masslessMomentum c E (2 : Fin 3)))

lemma photonHelicityEquiv_symm_apply :
    (photonHelicityEquiv c hE).symm u =
      ((circularBasis c hE).equivFun u 0, (circularBasis c hE).equivFun u 1) := rfl

/-- A photon polarized along x has equal helicity amplitudes. -/
lemma photonHelicityEquiv_symm_one_tmul_linearPolarization_zero :
    (photonHelicityEquiv c hE).symm ((1 : ℂ) ⊗ₜ linearPolarization c E 0) = (1/2, 1/2) := by
  rw [photonHelicityEquiv_symm_apply, circularBasis_equivFun_one_tmul_linearPolarization_zero]
  rfl

/-- A photon polarized along y has opposite helicity amplitudes. -/
lemma photonHelicityEquiv_symm_one_tmul_linearPolarization_one :
    (photonHelicityEquiv c hE).symm ((1 : ℂ) ⊗ₜ linearPolarization c E 1) = (-I/2, I/2) := by
  rw [photonHelicityEquiv_symm_apply, circularBasis_equivFun_one_tmul_linearPolarization_one]
  rfl

/-- The little group never mixes photon helicities. -/
lemma photonHelicityEquiv_symm_complexLittleGroupRep_apply
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    (photonHelicityEquiv c hE).symm
        (complexLittleGroupRep (masslessMomentum c E (2 : Fin 3)) A u) =
      (helicityRepresentation c hE (-2) A ((photonHelicityEquiv c hE).symm u).1,
        helicityRepresentation c hE 2 A ((photonHelicityEquiv c hE).symm u).2) := by
  exact Representation.IntertwiningMap.isIntertwining _ _
    (photonHelicityEquiv c hE).symm.toIntertwiningMap A u

/-!

## B. Polarizations of definite helicity

-/

/-- A nonzero photon polarization has definite helicity exactly when only the amplitude
of that helicity is present. -/
lemma forall_complexLittleGroupRep_eq_smul_iff (hu : u ≠ 0) (n : ℤ) :
    (∀ A, complexLittleGroupRep (masslessMomentum c E (2 : Fin 3)) A u =
      ((helicityPhase c hE A : ℂ) ^ n) • u) ↔
      (n = -2 ∧ ((photonHelicityEquiv c hE).symm u).2 = 0) ∨
      (n = 2 ∧ ((photonHelicityEquiv c hE).symm u).1 = 0) := by
  conv_lhs =>
    enter [A]
    rw [← (EquivLike.injective (photonHelicityEquiv c hE).symm).eq_iff,
      photonHelicityEquiv_symm_complexLittleGroupRep_apply, map_smul, Prod.ext_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set v := (photonHelicityEquiv c hE).symm u with hv
  constructor
  · intro h
    have h₁ (ha : v.1 ≠ 0) : n = -2 :=
      eq_of_forall_helicityRepresentation_apply_eq (c := c) hE ha fun A => (h A).1.symm
    have h₂ (ha : v.2 ≠ 0) : n = 2 :=
      eq_of_forall_helicityRepresentation_apply_eq (c := c) hE ha fun A => (h A).2.symm
    by_cases ha : v.1 = 0
    · refine Or.inr ⟨h₂ fun hb => hu ?_, ha⟩
      apply (EquivLike.injective (photonHelicityEquiv c hE).symm)
      rw [map_zero, ← hv]
      exact Prod.ext ha hb
    · exact Or.inl ⟨h₁ ha, by by_contra hb; have := h₂ hb; have := h₁ ha; omega⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) A <;> simp [helicityRepresentation_apply, h]

end Vector

end Lorentz
