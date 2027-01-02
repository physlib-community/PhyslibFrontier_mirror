/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.PolarizationRepresentationEquiv
public import PhyslibFrontier.Relativity.Poincare.StandardCircularPolarization
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.PhotonHelicityEquiv
/-!

# Photon helicity amplitudes as covariant polarization wave functions

## i. Overview

In Wigner's classification a photon is a massless particle with the two helicities `+1` and
`-1`. Its state is a pair of wave functions on the positive-energy light cone, one for each
helicity. A Poincaré transformation multiplies each by a phase, the helicity phase of the Wigner
element. This is the induced representation of the product of the two helicity representations,
with labels `-2` and `2`. The helicity representation with label `-2 s` acts on the amplitude of
helicity `s`. So label `-2` belongs to helicity `+1`, and label `2` to helicity `-1`. The Wigner
element is the little-group element that a Poincaré transformation induces at a momentum.

In quantum field theory the same photon is described by a covariant wave function. It gives a
complex polarization at each four-momentum `k` on the light cone, and a Poincaré transformation
carries it along directly. This is `Lorentz.ISL2C.polarizationRepresentation`.

This module joins the two descriptions. The equivalence
`Lorentz.ISL2C.photonPolarizationRepresentationEquiv` adds up the two helicity amplitudes at `k`,
each times the circular polarization of its helicity at `k`, given by
`Lorentz.ISL2C.standardCircularPolarization`.
It commutes with Poincaré transformations, and the covariant wave function does not depend on the
choice of standard Lorentz transformations. A covariant wave function has a definite helicity at a
momentum exactly when the amplitude of the other helicity vanishes there.

The two circular polarizations at each momentum are orthogonal in the Hermitian Minkowski
product, each with square `-2`. So minus the Hermitian Minkowski square of the covariant wave
function at a momentum is twice the sum of the squared moduli of the two helicity amplitudes.
Up to the factor two, the Lorentz-invariant product of the polarizations is the inner product of
Wigner's helicity amplitudes. Integrated over the light cone, it gives minus twice the inner
product of the square-integrable helicity wave functions.

## ii. Key results

- `Lorentz.ISL2C.photonPolarizationRepresentationEquiv` : the induced photon representation is
  equivalent to the covariant polarization wave functions on the light cone.
- `Lorentz.ISL2C.photonPolarizationRepresentationEquiv_apply` : the covariant wave function is the
  sum of the two helicity amplitudes times their circular polarizations.
- `Lorentz.ISL2C.photonPolarizationRepresentationEquiv_inducedRepresentation` : the equivalence
  commutes with Poincaré transformations.
- `Lorentz.ISL2C.inducedRepresentationEquiv_trans_photonPolarizationRepresentationEquiv` : the
  covariant wave function does not depend on the choice of standard transformations.
- `Lorentz.ISL2C.photonPolarizationRepresentationEquiv_apply_mem_span_iff_snd_eq_zero` : the
  covariant wave function has helicity `+1` at a momentum exactly when the amplitude of helicity
  `-1` vanishes there.
- `Lorentz.ISL2C.photonPolarizationRepresentationEquiv_apply_mem_span_iff_fst_eq_zero` : the
  covariant wave function has helicity `-1` at a momentum exactly when the amplitude of helicity
  `+1` vanishes there.
- `Lorentz.ISL2C.hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply` : the
  Hermitian Minkowski product of two covariant wave functions is minus twice the inner product of
  their helicity amplitudes.
- `Lorentz.ISL2C.neg_re_hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply_self` :
  minus the Hermitian Minkowski square is twice the sum of the squared moduli of the amplitudes.
- `Lorentz.ISL2C.integral_hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply` :
  for square-integrable helicity wave functions, its integral over the light cone is minus twice
  the sum of their inner products.

## iii. Table of contents

- A. The equivalence
- B. Independence of the choice of standard transformations
- C. Covariant wave functions of definite helicity
- D. The Hermitian Minkowski product

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields and their gauge
  freedom. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>.
  [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup TensorProduct
open Lorentz.Vector (masslessMomentum circularPolarization helicityRepresentation
  photonHelicityEquiv photonHelicityEquiv_apply)
open Lorentz.Vector.PolarizationSpace (transport complexLittleGroupRep)

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The equivalence

-/

/-- The equivalence between Wigner's induced photon wave functions and the covariant polarization
wave functions on the light cone. Here `ℏ` is the reduced Planck constant and `L` the standard
Lorentz transformations from the momentum of a photon of energy `E` moving along the z axis, with
`c` the speed of light. An induced wave function gives at each momentum `k` a pair of amplitudes,
of helicity `+1` and `-1`. Its covariant wave function at `k` is the first amplitude times the
circular polarization of helicity `+1` carried to `k` by `L k`, plus the second amplitude times
that of helicity `-1`. -/
noncomputable def photonPolarizationRepresentationEquiv (ℏ : ℝ)
    (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (hE : E ≠ 0) :
    (inducedRepresentation ℏ L
      ((helicityRepresentation c hE (-2)).prod (helicityRepresentation c hE 2))).Equiv
      (polarizationRepresentation ℏ (masslessMomentum c E (2 : Fin 3))) :=
  (inducedRepresentationCongr ℏ L (photonHelicityEquiv c hE)).trans
    (polarizationRepresentationEquiv ℏ L)

variable (ℏ : ℝ) (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3)))
  (hE : E ≠ 0)

lemma photonPolarizationRepresentationEquiv_eq_trans :
    photonPolarizationRepresentationEquiv ℏ L hE =
      (inducedRepresentationCongr ℏ L (photonHelicityEquiv c hE)).trans
        (polarizationRepresentationEquiv ℏ L) := rfl

/-- The covariant photon wave function at a momentum is the amplitude of helicity `+1` times the
circular polarization of helicity `+1` there, plus the amplitude of helicity `-1` times the
circular polarization of helicity `-1`. -/
lemma photonPolarizationRepresentationEquiv_apply
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    photonPolarizationRepresentationEquiv ℏ L hE ψ k =
      (ψ k).1 • standardCircularPolarization L 1 k.2 +
        (ψ k).2 • standardCircularPolarization L (-1) k.2 := by
  rw [photonPolarizationRepresentationEquiv_eq_trans, Representation.Equiv.trans_apply,
    polarizationRepresentationEquiv_apply, inducedRepresentationCongr_apply,
    photonHelicityEquiv_apply, map_add, map_smul, map_smul]
  rfl

/-- The induced photon wave function at a momentum gives the helicity amplitudes of the covariant
polarization carried back to the momentum of a photon moving along the z axis. -/
lemma photonPolarizationRepresentationEquiv_symm_apply
    (ψ : (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    (photonPolarizationRepresentationEquiv ℏ L hE).symm ψ k =
      (photonHelicityEquiv c hE).symm ((transport (inv_smul_eq_iff.mpr
        (L.toLorentzGroup_smul_eq k.2).symm)).baseChange ℂ (ψ k)) := rfl

/-- Turning a pair of photon helicity amplitudes into a covariant polarization wave function
commutes with Poincaré transformations. -/
lemma photonPolarizationRepresentationEquiv_inducedRepresentation (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ) :
    photonPolarizationRepresentationEquiv ℏ L hE (inducedRepresentation ℏ L
        ((helicityRepresentation c hE (-2)).prod (helicityRepresentation c hE 2)) g ψ) =
      polarizationRepresentation ℏ _ g (photonPolarizationRepresentationEquiv ℏ L hE ψ) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (photonPolarizationRepresentationEquiv ℏ L hE).toIntertwiningMap g ψ

/-- If the standard Lorentz transformation of a photon moving along the z axis is the identity,
its covariant wave function there has the circular polarizations of that photon. -/
lemma photonPolarizationRepresentationEquiv_apply_of_apply_eq_one
    (hL : L (masslessMomentum c E (2 : Fin 3)) = 1)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ) :
    photonPolarizationRepresentationEquiv ℏ L hE ψ
        ⟨masslessMomentum c E (2 : Fin 3), MulAction.mem_orbit_self _⟩ =
      (ψ ⟨masslessMomentum c E (2 : Fin 3), MulAction.mem_orbit_self _⟩).1 •
          circularPolarization c E 1 +
        (ψ ⟨masslessMomentum c E (2 : Fin 3), MulAction.mem_orbit_self _⟩).2 •
          circularPolarization c E (-1) := by
  rw [photonPolarizationRepresentationEquiv_apply, standardCircularPolarization_masslessMomentum L
    1 hL, standardCircularPolarization_masslessMomentum L (-1) hL]

/-!

## B. Independence of the choice of standard transformations

-/

/-- The covariant photon wave function of a pair of helicity amplitudes does not depend on the
choice of standard Lorentz transformations used to define the amplitudes. -/
lemma inducedRepresentationEquiv_trans_photonPolarizationRepresentationEquiv
    (L' : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) :
    (inducedRepresentationEquiv ℏ L
        ((helicityRepresentation c hE (-2)).prod (helicityRepresentation c hE 2)) L').trans
      (photonPolarizationRepresentationEquiv ℏ L' hE) =
      photonPolarizationRepresentationEquiv ℏ L hE :=
  inducedRepresentationEquiv_trans_inducedRepresentationCongr_trans_polarizationRepresentationEquiv
    ℏ L (photonHelicityEquiv c hE) L'

/-!

## C. Covariant wave functions of definite helicity

-/

/-- The covariant photon wave function is circularly polarized with helicity `+1` at a momentum
exactly when the amplitude of helicity `-1` vanishes there. -/
lemma photonPolarizationRepresentationEquiv_apply_mem_span_iff_snd_eq_zero
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    photonPolarizationRepresentationEquiv ℏ L hE ψ k ∈
        ℂ ∙ standardCircularPolarization L 1 k.2 ↔ (ψ k).2 = 0 := by
  rw [photonPolarizationRepresentationEquiv_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact (LinearIndependent.pair_iff.1 (linearIndependent_standardCircularPolarization L hE k.2)
      ((ψ k).1 - a) (ψ k).2 (by rw [sub_smul, ha]; abel)).2
  · intro h
    exact ⟨(ψ k).1, by rw [h, zero_smul, add_zero]⟩

/-- The covariant photon wave function is circularly polarized with helicity `-1` at a momentum
exactly when the amplitude of helicity `+1` vanishes there. -/
lemma photonPolarizationRepresentationEquiv_apply_mem_span_iff_fst_eq_zero
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    photonPolarizationRepresentationEquiv ℏ L hE ψ k ∈
        ℂ ∙ standardCircularPolarization L (-1) k.2 ↔ (ψ k).1 = 0 := by
  rw [photonPolarizationRepresentationEquiv_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact (LinearIndependent.pair_iff.1 (linearIndependent_standardCircularPolarization L hE k.2)
      (ψ k).1 ((ψ k).2 - a) (by rw [sub_smul, ha]; abel)).1
  · intro h
    exact ⟨(ψ k).2, by rw [h, zero_smul, zero_add]⟩

/-!

## D. The Hermitian Minkowski product

-/

open Lorentz.Vector.PolarizationSpace (hermitianMinkowskiForm)

/-- The Hermitian Minkowski product of two covariant photon wave functions at a momentum is minus
twice the sum, over the two helicities, of the products of their amplitudes with the first
conjugated. -/
lemma hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply
    (ψ ψ' : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    hermitianMinkowskiForm (k : Vector 3) (photonPolarizationRepresentationEquiv ℏ L hE ψ k)
        (photonPolarizationRepresentationEquiv ℏ L hE ψ' k) =
      -2 * (star (ψ k).1 * (ψ' k).1 + star (ψ k).2 * (ψ' k).2) := by
  simp only [photonPolarizationRepresentationEquiv_apply, map_add, map_smulₛₗ, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
    hermitianMinkowskiForm_standardCircularPolarization]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Complex.star_def]
  ring

/-- Minus the Hermitian Minkowski square of a covariant photon wave function at a momentum is twice
the sum of the squared moduli of its two helicity amplitudes there. -/
lemma neg_re_hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply_self
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    -(hermitianMinkowskiForm (k : Vector 3) (photonPolarizationRepresentationEquiv ℏ L hE ψ k)
        (photonPolarizationRepresentationEquiv ℏ L hE ψ k)).re =
      2 * (‖(ψ k).1‖ ^ 2 + ‖(ψ k).2‖ ^ 2) := by
  simp only [hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply, Complex.star_def,
    Complex.conj_mul']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

open MeasureTheory in
/-- For two photon states, each given by a pair of square-integrable helicity wave functions, the
integral over the light cone of the Hermitian Minkowski product of their covariant wave functions
is minus twice the sum of the inner products of their helicity wave functions. -/
lemma integral_hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply
    (μ : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))))
    (f₁ f₂ f₁' f₂' : Lp ℂ 2 μ) :
    ∫ k, hermitianMinkowskiForm (k : Vector 3)
        (photonPolarizationRepresentationEquiv ℏ L hE (fun p => (f₁ p, f₂ p)) k)
        (photonPolarizationRepresentationEquiv ℏ L hE (fun p => (f₁' p, f₂' p)) k) ∂μ =
      -2 * (inner ℂ f₁ f₁' + inner ℂ f₂ f₂') := by
  simp only [hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply, Complex.star_def,
    ← RCLike.inner_apply']
  rw [integral_const_mul, integral_add (L2.integrable_inner f₁ f₁') (L2.integrable_inner f₂ f₂'),
    L2.inner_def, L2.inner_def]

end Lorentz.ISL2C
