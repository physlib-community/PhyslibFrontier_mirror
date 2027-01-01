/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.CircularBasis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexTransport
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

A Lorentz transformation carries this decomposition to any momentum on the same orbit.
The two amplitudes still transform separately under the conjugate little group.

Two matrices of `SL(2, ℂ)` can take the momentum of this photon to the same momentum. Then they
differ by a little-group element, and the transported polarizations differ by its action. It acts
separately on the two helicity amplitudes.

## ii. Key results

- `Lorentz.Vector.photonHelicityEquiv` : the equivalence from pairs of amplitudes to physical
  polarizations.
- `Lorentz.Vector.photonHelicityEquiv_symm_complexLittleGroupRep_apply` : the little-group
  action on the amplitudes.
- `Lorentz.Vector.forall_complexLittleGroupRep_eq_smul_iff` : classification of the nonzero
  polarizations of definite helicity.
- `Lorentz.Vector.forall_complexLittleGroupRep_toLorentzGroup_smul_eq_smul_iff` : definite
  helicity in a transformed frame.
- `Lorentz.Vector.baseChange_transport_photonHelicityEquiv` : two `SL(2, ℂ)` matrices that take
  the momentum of a photon moving along the z axis to the same momentum transport its
  polarizations in ways differing by a phase on each helicity amplitude.

## iii. Table of contents

- A. From amplitudes to polarizations
- B. Polarizations of definite helicity
- C. Helicity along the photon orbit
- D. Transport by two matrices with the same final momentum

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

/-!

## C. Helicity along the photon orbit

-/

local notation "q₀" => masslessMomentum c E (2 : Fin 3)

variable (A : SL(2, ℂ))

/-- Every photon polarization has unique circular amplitudes in the transformed frame. -/
lemma existsUnique_complexTransport_photonHelicityEquiv_eq
    (x : ℂ ⊗[ℝ] PolarizationSpace (toLorentzGroup A • q₀)) :
    ∃! a : ℂ × ℂ, complexTransport A q₀ (photonHelicityEquiv c hE a) = x := by
  exact (EquivLike.bijective ((photonHelicityEquiv c hE).trans
    (complexTransport A q₀))).existsUnique x

/-- The little group acts separately on the two transported photon helicities. -/
lemma complexLittleGroupRep_complexTransport_photonHelicityEquiv_apply
    (B : (MulAction.stabilizer (restricted 3) q₀).comap toRestrictedLorentzGroup) (a : ℂ × ℂ) :
    complexLittleGroupRep (toLorentzGroup A • q₀) (littleGroupConj A q₀ B)
        (complexTransport A q₀ (photonHelicityEquiv c hE a)) =
      complexTransport A q₀ (photonHelicityEquiv c hE
        (helicityRepresentation c hE (-2) B a.1, helicityRepresentation c hE 2 B a.2)) := by
  rw [← complexTransport_complexLittleGroupRep_apply]
  exact congrArg (complexTransport A q₀)
    (Representation.IntertwiningMap.isIntertwining _ _
      (photonHelicityEquiv c hE).toIntertwiningMap B a).symm

/-- A nonzero photon polarization has helicity plus one (minus one) exactly when its minus
(plus) circular amplitude vanishes after transport back to the reference momentum. -/
lemma forall_complexLittleGroupRep_toLorentzGroup_smul_eq_smul_iff
    (x : ℂ ⊗[ℝ] PolarizationSpace (toLorentzGroup A • q₀)) (hx : x ≠ 0) (n : ℤ) :
    (∀ B, complexLittleGroupRep (toLorentzGroup A • q₀) B x =
      ((helicityPhase c hE ((littleGroupConj A q₀).symm B) : ℂ) ^ n) • x) ↔
      (n = -2 ∧ ((photonHelicityEquiv c hE).symm ((complexTransport A q₀).symm x)).2 = 0) ∨
      (n = 2 ∧ ((photonHelicityEquiv c hE).symm ((complexTransport A q₀).symm x)).1 = 0) := by
  have hu : (complexTransport A q₀).symm x ≠ 0 := by
    exact fun h => hx (EquivLike.injective (complexTransport A q₀).symm
      (h.trans (map_zero _).symm))
  rw [← forall_complexLittleGroupRep_eq_smul_iff hE _ hu,
    (littleGroupConj A q₀).surjective.forall]
  refine forall_congr' fun B => ?_
  rw [MulEquiv.symm_apply_apply, ← (EquivLike.injective (complexTransport A q₀)).eq_iff
    (a := complexLittleGroupRep q₀ B _), complexTransport_complexLittleGroupRep_apply,
    map_smul, Representation.Equiv.apply_symm_apply]

/-!

## D. Transport by two matrices with the same final momentum

-/

variable {p : Vector 3} {A₁ A₂ : SL(2, ℂ)}

/-- Two `SL(2, ℂ)` matrices that take the momentum of a photon moving along the z axis to the same
momentum transport its polarizations in ways differing only by a phase on each of the two helicity
amplitudes. -/
lemma baseChange_transport_photonHelicityEquiv
    (B : (MulAction.stabilizer (restricted 3) q₀).comap toRestrictedLorentzGroup)
    (hB : A₂ = A₁ * B) (h : toLorentzGroup A₁ • q₀ = p) (h' : toLorentzGroup A₂ • q₀ = p)
    (a : ℂ × ℂ) :
    (transport h').baseChange ℂ (photonHelicityEquiv c hE a) =
      (transport h).baseChange ℂ (photonHelicityEquiv c hE
        (helicityRepresentation c hE (-2) B a.1, helicityRepresentation c hE 2 B a.2)) := by
  rw [baseChange_transport_eq_comp_complexLittleGroupRep B hB h h', LinearMap.comp_apply]
  exact congrArg _ (Representation.IntertwiningMap.isIntertwining _ _
    (photonHelicityEquiv c hE).toIntertwiningMap B a).symm

end Vector

end Lorentz
