/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import PhyslibFrontier.Relativity.Poincare.TranslationPhase
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Transport
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.HermitianMinkowskiForm
/-!

# The Poincaré action on polarization wave functions

## i. Overview

A particle described by a vector potential, such as a photon or a massive vector boson, has a
polarization as well as a four-momentum. In momentum space its state is a wave function that
gives, at each four-momentum `k` on an orbit of the restricted Lorentz group, a complex
polarization at `k`. This polarization is an element of
`ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace k`. It is a four-vector obeying the Lorenz condition, up
to gauge shifts along `k`. For a photon the gauge shifts remove the unphysical longitudinal
polarization.

A Poincaré transformation acts on such a wave function directly, with no choice of reference
frame. Let `k'` be the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`, which the Poincaré
transformation `g` moves to `k`. Then the new wave function at `k` is the old polarization at
`k'`, carried to `k` by the Lorentz transformation of `g` and multiplied by the translation phase.
This is `Lorentz.ISL2C.polarizationRepresentation`. It is the form in which vector fields are
usually written in quantum field theory.

Wigner's induced representation describes the same states through standard Lorentz
transformations, with the polarization at the reference momentum. The two descriptions are
equivalent. This is proved in `Lorentz.ISL2C.polarizationRepresentationEquiv`.

A Poincaré transformation preserves the Hermitian Minkowski product of the polarizations of two
wave functions, taken at corresponding momenta. The translation phase has modulus one, and the
Lorentz transformation preserves the Minkowski product. For a massive or massless particle minus
this product is positive definite, so it is the pointwise inner product of the one-particle states.
For a Lorentz-invariant measure on the orbit, its integral over the orbit is therefore unchanged
by Poincaré transformations.

## ii. Key results

- `Lorentz.ISL2C.polarizationRepresentation` : the Poincaré action on polarization wave
  functions over a momentum orbit.
- `Lorentz.ISL2C.polarizationRepresentation_apply_tmul_mk` : the action on a polarization given by
  a four-vector and a complex amplitude.
- `Lorentz.ISL2C.polarizationRepresentation_ofTranslation_apply` : a translation multiplies the
  wave function by the phase of each momentum.
- `Lorentz.ISL2C.polarizationRepresentation_ofSL2C_apply` : a Lorentz transformation only carries
  the polarizations to the new momenta.
- `Lorentz.ISL2C.polarizationRepresentation_apply_eq_zero_iff` : the transformed wave function
  vanishes exactly at the moved momenta where the old one vanishes.
- `Lorentz.ISL2C.hermitianMinkowskiForm_polarizationRepresentation_apply` : a Poincaré
  transformation preserves the Hermitian Minkowski product of two wave functions at corresponding
  momenta.
- `Lorentz.ISL2C.integral_hermitianMinkowskiForm_polarizationRepresentation_apply` : for a
  Lorentz-invariant measure, it preserves the integral of this product over the orbit.

## iii. Table of contents

- A. The Poincaré action on polarization wave functions
- B. Translations and Lorentz transformations
- C. The Hermitian Minkowski product

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields and their gauge
  freedom. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>.
  [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup TensorProduct
open scoped Lorentz.Vector
open Lorentz.Vector.PolarizationSpace (transport transport_mk baseChange_transport_apply_congr
  baseChange_transport_apply_of_eq_one)

/-!

## A. The Poincaré action on polarization wave functions

-/

/-- The Poincaré action on polarization wave functions over the orbit of the four-momentum `q`.
Here `ℏ` is the reduced Planck constant. A wave function gives a complex polarization at each
four-momentum `k` of the orbit.

Let `k'` be the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`, which the Poincaré
transformation `g` moves to `k`. Then `g` sends the wave function `ψ` to the wave function whose
value at `k` is the polarization `ψ k'` carried to `k` by the Lorentz transformation of `g`, times
the translation phase `translationPhase ℏ g k'`. -/
noncomputable def polarizationRepresentation (ℏ : ℝ) (q : Vector 3) :
    Representation ℂ ISL2C ((k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3)) where
  toFun g :=
    { toFun ψ k := (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
          (transport (toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k)).baseChange
            ℂ (ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k))
      map_add' ψ φ := by
        funext k
        rw [Pi.add_apply, Pi.add_apply, map_add, smul_add]
      map_smul' a ψ := by
        funext k
        rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm, RingHom.id_apply] }
  map_one' := by
    refine LinearMap.ext fun ψ => funext fun k => ?_
    have hk : toRestrictedLorentzGroup (1 : ISL2C)⁻¹.lorentz • k = k := by
      rw [inv_one, lorentz_one, map_one, one_smul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, translationPhase_one, Circle.coe_one, one_smul,
      one_apply_eq_self]
    rw [baseChange_transport_apply_congr ψ hk (Λ := toLorentzGroup (1 : ISL2C).lorentz)
      (by rw [lorentz_one, map_one]) _ (one_smul (LorentzGroup 3) (k : Vector 3))]
    exact baseChange_transport_apply_of_eq_one rfl _ _
  map_mul' g h := by
    refine LinearMap.ext fun ψ => funext fun k => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    have hg (g : ISL2C) (k : MulAction.orbit (restricted 3) q) : toLorentzGroup g.lorentz •
        ((toRestrictedLorentzGroup g⁻¹.lorentz • k : MulAction.orbit (restricted 3) q) :
          Vector 3) = k :=
      toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k
    have hk : toRestrictedLorentzGroup (g * h)⁻¹.lorentz • k = toRestrictedLorentzGroup
        h⁻¹.lorentz • toRestrictedLorentzGroup g⁻¹.lorentz • k := by
      rw [mul_inv_rev, lorentz_mul, map_mul, mul_smul]
    have hh : momentumAction.smul h (toRestrictedLorentzGroup h⁻¹.lorentz •
        toRestrictedLorentzGroup g⁻¹.lorentz • (k : Vector 3)) =
        toRestrictedLorentzGroup g⁻¹.lorentz • (k : Vector 3) :=
      momentumAction_smul_inv_smul h _
    rw [map_smul, smul_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← Lorentz.Vector.PolarizationSpace.transport_eq_comp_transport rfl _ _
        (by rw [mul_smul]; exact (congrArg (toLorentzGroup g.lorentz • ·) (hg h _)).trans (hg g k)),
      baseChange_transport_apply_congr ψ hk (Λ := toLorentzGroup (g * h).lorentz)
        (Γ := toLorentzGroup g.lorentz * toLorentzGroup h.lorentz)
        (by rw [lorentz_mul, map_mul]) _
        (by rw [mul_smul]; exact (congrArg (toLorentzGroup g.lorentz • ·) (hg h _)).trans (hg g k))]
    congr 1
    rw [translationPhase_mul]
    simp only [mul_inv_rev, lorentz_mul, map_mul, mul_smul, MulAction.orbit.coe_smul, hh,
      Circle.coe_mul]

variable (ℏ : ℝ) {q : Vector 3}

/-- The transformed polarization wave function at a momentum is the old polarization at the
momentum that the Poincaré transformation moves there, carried along and multiplied by the
translation phase. -/
lemma polarizationRepresentation_apply (g : ISL2C)
    (ψ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) :
    polarizationRepresentation ℏ q g ψ k =
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        (transport (toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k)).baseChange
          ℂ (ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k)) :=
  rfl

/-- A Poincaré transformation sends the polarization of a four-vector to the polarization of the
transformed four-vector, with the amplitude multiplied by the translation phase. -/
lemma polarizationRepresentation_apply_tmul_mk (g : ISL2C)
    (ψ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) (a : ℂ) (ε : Vector 3)
    (hε : ⟪((toRestrictedLorentzGroup g⁻¹.lorentz • k : MulAction.orbit (restricted 3) q) :
      Vector 3), ε⟫ₘ = 0)
    (hψ : ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k) =
      a ⊗ₜ Lorentz.Vector.PolarizationSpace.mk _ ε hε) :
    polarizationRepresentation ℏ q g ψ k =
      ((translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) * a) ⊗ₜ
        Lorentz.Vector.PolarizationSpace.mk (k : Vector 3) (toLorentzGroup g.lorentz • ε)
          (by rw [← toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k,
            Lorentz.Vector.minkowskiProduct_invariant]; exact hε) := by
  rw [polarizationRepresentation_apply, hψ, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
    smul_eq_mul]
  exact congrArg _ (transport_mk _ hε)

/-- The transformed wave function vanishes at a momentum `k` exactly when the old one vanishes at
the momentum that the Poincaré transformation moves to `k`. -/
lemma polarizationRepresentation_apply_eq_zero_iff (g : ISL2C)
    (ψ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) :
    polarizationRepresentation ℏ q g ψ k = 0 ↔
      ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k) = 0 := by
  rw [polarizationRepresentation_apply, smul_eq_zero_iff_right (Circle.coe_ne_zero _)]
  constructor
  · intro h
    have h' := congrArg (LinearMap.baseChange ℂ (transport (inv_smul_eq_iff.mpr
      (toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k).symm))) h
    rwa [Lorentz.Vector.PolarizationSpace.baseChange_transport_inv_baseChange_transport,
      map_zero] at h'
  · intro h
    rw [h, map_zero]

/-!

## B. Translations and Lorentz transformations

-/

/-- A translation multiplies the polarization wave function at each four-momentum by the
plane-wave phase of that four-momentum. -/
lemma polarizationRepresentation_ofTranslation_apply (a : SpaceTime 3)
    (ψ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) :
    polarizationRepresentation ℏ q (ofTranslation a) ψ k =
      (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • ψ k := by
  have hk : toRestrictedLorentzGroup (ofTranslation a)⁻¹.lorentz • k = k := by
    rw [lorentz_inv, lorentz_ofTranslation, inv_one, map_one, one_smul]
  rw [polarizationRepresentation_apply, baseChange_transport_apply_congr ψ hk
      (Λ := toLorentzGroup (ofTranslation a).lorentz) (by rw [lorentz_ofTranslation, map_one]) _
      (one_smul (LorentzGroup 3) (k : Vector 3)),
    baseChange_transport_apply_of_eq_one rfl]
  simp only [translationPhase_ofTranslation, lorentz_inv, lorentz_ofTranslation, inv_one, map_one,
    one_smul]

/-- A Lorentz transformation carries the polarization at the momentum it moves to `k` over to `k`,
with no phase. -/
lemma polarizationRepresentation_ofSL2C_apply (A : SL(2, ℂ))
    (ψ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) :
    polarizationRepresentation ℏ q (ofSL2C A) ψ k =
      (transport (toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul A k)).baseChange ℂ
        (ψ (toRestrictedLorentzGroup A⁻¹ • k)) := by
  rw [polarizationRepresentation_apply, translationPhase_ofSL2C, Circle.coe_one, one_smul]
  rfl

/-!

## C. The Hermitian Minkowski product

-/

open Lorentz.Vector.PolarizationSpace (hermitianMinkowskiForm
  hermitianMinkowskiForm_baseChange_transport)

/-- A Poincaré transformation preserves the Hermitian Minkowski product of the polarizations of two
covariant wave functions, taken at corresponding momenta. -/
lemma hermitianMinkowskiForm_polarizationRepresentation_apply (g : ISL2C)
    (ψ φ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) :
    hermitianMinkowskiForm (k : Vector 3) (polarizationRepresentation ℏ q g ψ k)
        (polarizationRepresentation ℏ q g φ k) =
      hermitianMinkowskiForm _ (ψ (toRestrictedLorentzGroup g⁻¹.lorentz • k))
        (φ (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  simp only [polarizationRepresentation_apply, map_smulₛₗ, LinearMap.smul_apply,
    hermitianMinkowskiForm_baseChange_transport, smul_eq_mul, RingHom.id_apply]
  rw [← mul_assoc, mul_comm _ (starRingEnd ℂ _), Complex.conj_mul', Circle.norm_coe,
    Complex.ofReal_one, one_pow, one_mul]
  rfl

open MeasureTheory in
/-- For a Lorentz-invariant measure on the momentum orbit, a Poincaré transformation preserves the
integral over the orbit of the Hermitian Minkowski product of two covariant wave functions. -/
lemma integral_hermitianMinkowskiForm_polarizationRepresentation_apply
    (μ : Measure (MulAction.orbit (restricted 3) q))
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ] (g : ISL2C)
    (ψ φ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3)) :
    ∫ k, hermitianMinkowskiForm (k : Vector 3) (polarizationRepresentation ℏ q g ψ k)
        (polarizationRepresentation ℏ q g φ k) ∂μ =
      ∫ k, hermitianMinkowskiForm (k : Vector 3) (ψ k) (φ k) ∂μ := by
  simp only [hermitianMinkowskiForm_polarizationRepresentation_apply]
  exact integral_smul_eq_self (μ := μ)
    (fun k : MulAction.orbit (restricted 3) q => hermitianMinkowskiForm (k : Vector 3) (ψ k) (φ k))

end Lorentz.ISL2C
