/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.PolarizationRepresentation
/-!

# Induced and covariant polarization wave functions

## i. Overview

The states of a vector particle, such as a photon or a massive vector boson, can be written in
two ways. In Wigner's induced representation the wave function gives, at each four-momentum `k`
on the orbit of a reference momentum `q`, a complex polarization at `q`. A Poincaré transformation
turns it by the Wigner element, an element of the little group of `q`. In the covariant form,
`Lorentz.ISL2C.polarizationRepresentation`, the wave function gives a polarization at `k` itself,
and a Poincaré transformation carries it along directly.

The standard Lorentz transformation `L k` takes `q` to `k`. Carrying each polarization at `q` to
`k` along it turns an induced wave function into a covariant one. This map is an equivalence of
representations of the Poincaré cover, `Lorentz.ISL2C.polarizationRepresentationEquiv`. So the
covariant form describes the same particle as the induced one, for every orbit and every choice of
standard transformations. Another choice of standard transformations changes the induced wave
function at each momentum by the action of a little-group element. It leaves the covariant wave
function unchanged. The same holds when the induced wave function takes values in any spin
representation equivalent to the complex polarizations, such as the two photon helicities or the
spin states of a massive vector boson.

The equivalence also preserves the Hermitian Minkowski product of the polarizations at each
momentum, since it only carries them along Lorentz transformations.

## ii. Key results

- `Lorentz.ISL2C.polarizationRepresentationEquiv` : the induced and the covariant polarization wave
  functions form equivalent representations.
- `Lorentz.ISL2C.polarizationRepresentationEquiv_inducedRepresentation` : the equivalence commutes
  with Poincaré transformations.
- `Lorentz.ISL2C.inducedRepresentationEquiv_trans_polarizationRepresentationEquiv` : the covariant
  wave function does not depend on the choice of standard transformations.
- `Lorentz.ISL2C.hermitianMinkowskiForm_polarizationRepresentationEquiv_apply` : the equivalence
  preserves the Hermitian Minkowski product of the polarizations at each momentum.

## iii. Table of contents

- A. The equivalence
- B. Independence of the choice of standard transformations
- C. The Hermitian Minkowski product

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields and their gauge
  freedom. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>.
  [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup TensorProduct
open Lorentz.Vector.PolarizationSpace (transport complexLittleGroupRep complexLittleGroupRep_apply
  transport_eq_littleGroupRep baseChange_transport_apply_congr)

variable {q : Vector 3}

/-!

## A. The equivalence

-/

/-- The equivalence between Wigner's induced wave functions with values in the complex
polarizations at the reference momentum `q`, and the covariant polarization wave functions. Here
`ℏ` is the reduced Planck constant. The standard Lorentz transformation `L k` carries the
polarization at `q` to the momentum `k`. -/
noncomputable def polarizationRepresentationEquiv (ℏ : ℝ) (L : StandardLorentzTransformation q) :
    (inducedRepresentation ℏ L (complexLittleGroupRep q)).Equiv
      (polarizationRepresentation ℏ q) :=
  Representation.Equiv.mk
    { toFun φ k := (transport (L.toLorentzGroup_smul_eq k.2)).baseChange ℂ (φ k)
      invFun ψ k :=
        (transport (inv_smul_eq_iff.mpr (L.toLorentzGroup_smul_eq k.2).symm)).baseChange ℂ (ψ k)
      map_add' φ φ' := funext fun k => map_add _ (φ k) (φ' k)
      map_smul' a φ := funext fun k => map_smul _ a (φ k)
      left_inv φ := funext fun k =>
        Lorentz.Vector.PolarizationSpace.baseChange_transport_inv_baseChange_transport _ (φ k)
      right_inv ψ := funext fun k =>
        Lorentz.Vector.PolarizationSpace.baseChange_transport_baseChange_transport_inv _ (ψ k) }
    fun g => by
      refine LinearMap.ext fun φ => funext fun k => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inducedRepresentation_apply, polarizationRepresentation_apply, map_smul]
      congr 1
      have hgk : momentumAction.smul g ((toRestrictedLorentzGroup g⁻¹.lorentz • k :
          MulAction.orbit (restricted 3) q) : Vector 3) = k :=
        momentumAction_smul_inv_smul g k
      have hW := lorentz_eq_mul_wignerElement L g
        ((toRestrictedLorentzGroup g⁻¹.lorentz • k : MulAction.orbit (restricted 3) q) : Vector 3)
      rw [hgk] at hW
      have hΘ : toLorentzGroup (L k) * toLorentzGroup (wignerElement L g
          ((toRestrictedLorentzGroup g⁻¹.lorentz • k : MulAction.orbit (restricted 3) q) :
            Vector 3)) = toLorentzGroup g.lorentz * toLorentzGroup (L
          ((toRestrictedLorentzGroup g⁻¹.lorentz • k : MulAction.orbit (restricted 3) q) :
            Vector 3)) := by
        rw [← map_mul, ← map_mul]
        refine congrArg toLorentzGroup ?_
        rw [← inv_mul_cancel_right (L k * _) (L _), ← hW]
      rw [complexLittleGroupRep_apply, ← transport_eq_littleGroupRep, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← Lorentz.Vector.PolarizationSpace.transport_eq_comp_transport rfl _ _
          (by
            rw [mul_smul]
            exact (congrArg (toLorentzGroup (L k) • ·)
              (toLorentzGroup_smul_eq_of_mem_comap_stabilizer (Subtype.prop _))).trans
              (L.toLorentzGroup_smul_eq k.2)),
        ← Lorentz.Vector.PolarizationSpace.transport_eq_comp_transport rfl _ _
          (by
            rw [mul_smul]
            exact (congrArg (toLorentzGroup g.lorentz • ·) (L.toLorentzGroup_smul_eq
              (toRestrictedLorentzGroup g⁻¹.lorentz • k).2)).trans
              (toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k))]
      exact baseChange_transport_apply_congr φ rfl hΘ _ _

variable (ℏ : ℝ) (L : StandardLorentzTransformation q)

/-- The covariant wave function at a momentum `k` is the induced one carried to `k` by the
standard Lorentz transformation `L k`. -/
lemma polarizationRepresentationEquiv_apply
    (φ : MulAction.orbit (restricted 3) q → ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace q)
    (k : MulAction.orbit (restricted 3) q) :
    polarizationRepresentationEquiv ℏ L φ k =
      (transport (L.toLorentzGroup_smul_eq k.2)).baseChange ℂ (φ k) :=
  rfl

/-- The induced wave function at a momentum `k` is the covariant one carried back to the
reference momentum `q` of the orbit by the inverse of the standard Lorentz transformation `L k`. -/
lemma polarizationRepresentationEquiv_symm_apply
    (ψ : (k : MulAction.orbit (restricted 3) q) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) q) :
    (polarizationRepresentationEquiv ℏ L).symm ψ k =
      (transport (inv_smul_eq_iff.mpr (L.toLorentzGroup_smul_eq k.2).symm)).baseChange ℂ (ψ k) :=
  rfl

/-- Turning an induced polarization wave function into a covariant one commutes with Poincaré
transformations. -/
lemma polarizationRepresentationEquiv_inducedRepresentation (g : ISL2C)
    (φ : MulAction.orbit (restricted 3) q → ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace q) :
    polarizationRepresentationEquiv ℏ L (inducedRepresentation ℏ L (complexLittleGroupRep q) g φ) =
      polarizationRepresentation ℏ q g (polarizationRepresentationEquiv ℏ L φ) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (polarizationRepresentationEquiv ℏ L).toIntertwiningMap g φ

/-!

## B. Independence of the choice of standard transformations

-/

/-- The covariant polarization wave function of a state does not depend on the choice of standard
Lorentz transformations used to describe it as an induced wave function. -/
lemma inducedRepresentationEquiv_trans_polarizationRepresentationEquiv
    (L' : StandardLorentzTransformation q) :
    (inducedRepresentationEquiv ℏ L (complexLittleGroupRep q) L').trans
      (polarizationRepresentationEquiv ℏ L') = polarizationRepresentationEquiv ℏ L := by
  ext φ k
  rw [Representation.Equiv.trans_apply, polarizationRepresentationEquiv_apply,
    polarizationRepresentationEquiv_apply, inducedRepresentationEquiv_apply,
    Lorentz.Vector.PolarizationSpace.baseChange_transport_eq_comp_complexLittleGroupRep
      ⟨(L' k)⁻¹ * L k, L'.inv_mul_mem_comap_stabilizer L k.2⟩
      (mul_inv_cancel_left (L' k) (L k)).symm (L'.toLorentzGroup_smul_eq k.2)
      (L.toLorentzGroup_smul_eq k.2), LinearMap.comp_apply]

/-- A covariant polarization wave function built from any spin representation equivalent to the
complex polarizations at the reference momentum does not depend on the choice of standard Lorentz
transformations. -/
lemma
  inducedRepresentationEquiv_trans_inducedRepresentationCongr_trans_polarizationRepresentationEquiv
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V}
    (e : D.Equiv (complexLittleGroupRep q)) (L' : StandardLorentzTransformation q) :
    (inducedRepresentationEquiv ℏ L D L').trans
        ((inducedRepresentationCongr ℏ L' e).trans (polarizationRepresentationEquiv ℏ L')) =
      (inducedRepresentationCongr ℏ L e).trans (polarizationRepresentationEquiv ℏ L) := by
  ext ψ k
  rw [Representation.Equiv.trans_apply, Representation.Equiv.trans_apply,
    ← Representation.Equiv.trans_apply (inducedRepresentationEquiv ℏ L _ L'),
    inducedRepresentationEquiv_trans_inducedRepresentationCongr,
    Representation.Equiv.trans_apply, ← Representation.Equiv.trans_apply _
      (polarizationRepresentationEquiv ℏ L'),
    inducedRepresentationEquiv_trans_polarizationRepresentationEquiv,
    Representation.Equiv.trans_apply]

/-!

## C. The Hermitian Minkowski product

-/

open Lorentz.Vector.PolarizationSpace (hermitianMinkowskiForm
  hermitianMinkowskiForm_baseChange_transport)

/-- Turning induced polarization wave functions into covariant ones preserves the Hermitian
Minkowski product of their polarizations at each momentum. -/
lemma hermitianMinkowskiForm_polarizationRepresentationEquiv_apply
    (φ φ' : MulAction.orbit (restricted 3) q → ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace q)
    (k : MulAction.orbit (restricted 3) q) :
    hermitianMinkowskiForm (k : Vector 3) (polarizationRepresentationEquiv ℏ L φ k)
        (polarizationRepresentationEquiv ℏ L φ' k) = hermitianMinkowskiForm q (φ k) (φ' k) := by
  rw [polarizationRepresentationEquiv_apply, polarizationRepresentationEquiv_apply,
    hermitianMinkowskiForm_baseChange_transport]

end Lorentz.ISL2C
