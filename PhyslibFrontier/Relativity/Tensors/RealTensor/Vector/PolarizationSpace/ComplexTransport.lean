/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Transport
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexLittleGroupRep
/-!

# Lorentz transport of complex polarizations

## i. Overview

A lift `A` in `SL(2, ℂ)` takes a particle of four-momentum `k` to one of four-momentum
`toLorentzGroup A • k`. On complex polarizations we transform the real polarization vectors
and keep their complex coefficients. This gives an equivalence of spin representations
once the little groups are identified by `Lorentz.SL2C.littleGroupConj`.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.complexTransport` : equivalence of polarization actions.
- `Lorentz.Vector.PolarizationSpace.complexTransport_tmul` : action on a real polarization
  with complex amplitude.
- `Lorentz.Vector.PolarizationSpace.complexTransport_complexLittleGroupRep_apply` : transport
  intertwines the little-group actions.

## iii. Table of contents

- A. Equivalence along a momentum orbit

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits and little groups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C TensorProduct

/-!

## A. Equivalence along a momentum orbit

-/

/-- Transport of complex polarizations by the Lorentz transformation with lift `A`.
The little group at the initial four-momentum `k` acts at the final momentum through
conjugation by `A`. -/
noncomputable def complexTransport (A : SL(2, ℂ)) (k : Vector 3) :
    (complexLittleGroupRep k).Equiv ((complexLittleGroupRep (toLorentzGroup A • k)).comp
      (littleGroupConj A k).toMonoidHom) :=
  Representation.Equiv.mk
    (LinearEquiv.baseChange ℝ ℂ _ _ (LinearEquiv.ofLinearMap
      (transport (rfl : toLorentzGroup A • k = _))
      (transport (inv_smul_smul (toLorentzGroup A) k))
      (LinearMap.ext fun x => by
        obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
        rw [LinearMap.comp_apply, transport_mk, transport_mk, LinearMap.id_apply]
        exact mk_congr _ _ (smul_inv_smul _ _))
      (LinearMap.ext fun x =>
        transport_inv_transport (Λ := toLorentzGroup A) (k := k) rfl x)))
    fun B => AlgebraTensorModule.ext fun a x => by
      exact congrArg (fun y => a ⊗ₜ[ℝ] y) (transport_littleGroupRep_apply A B x)

variable (A : SL(2, ℂ)) {k : Vector 3}

lemma complexTransport_tmul (a : ℂ) (x : PolarizationSpace k) :
    complexTransport A k (a ⊗ₜ x) =
      a ⊗ₜ transport (rfl : toLorentzGroup A • k = _) x := rfl

lemma complexTransport_symm_tmul (a : ℂ) (x : PolarizationSpace (toLorentzGroup A • k)) :
    (complexTransport A k).symm (a ⊗ₜ x) =
      a ⊗ₜ transport (inv_smul_smul (toLorentzGroup A) k) x := rfl

/-- Transport intertwines the complex polarization actions of conjugate little groups. -/
lemma complexTransport_complexLittleGroupRep_apply
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) k).comap toRestrictedLorentzGroup)
    (x : ℂ ⊗[ℝ] PolarizationSpace k) :
    complexTransport A k (complexLittleGroupRep k B x) =
      complexLittleGroupRep (toLorentzGroup A • k) (littleGroupConj A k B)
        (complexTransport A k x) :=
  Representation.IntertwiningMap.isIntertwining _ _ (complexTransport A k).toIntertwiningMap B x

end Lorentz.Vector.PolarizationSpace
