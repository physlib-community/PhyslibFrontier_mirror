/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Transport
/-!

# Equivalent polarization representations in different frames

## i. Overview

Changing frame moves the momentum and conjugates its little group. Real polarization
transport gives an equivalence of representations after this identification of the groups.
Its inverse transports the polarization by the inverse Lorentz transformation.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.transportEquiv` : equivalence of real polarization actions.

## iii. Table of contents

- A. Real polarizations in different frames

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits and little groups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C

/-!

## A. Real polarizations in different frames

-/

/-- Real polarization transport from four-momentum `k` by the Lorentz transformation
with lift `A`, as an equivalence of little-group representations. -/
noncomputable def transportEquiv (A : SL(2, ℂ)) (k : Vector 3) :
    (littleGroupRep k).Equiv ((littleGroupRep (toLorentzGroup A • k)).comp
      (littleGroupConj A k).toMonoidHom) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (transport (rfl : toLorentzGroup A • k = _))
      (transport (inv_smul_smul (toLorentzGroup A) k))
      (LinearMap.ext fun x => by
        obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
        rw [LinearMap.comp_apply, transport_mk, transport_mk, LinearMap.id_apply]
        exact mk_congr _ _ (smul_inv_smul _ _))
      (LinearMap.ext fun x =>
        transport_inv_transport (Λ := toLorentzGroup A) (k := k) rfl x))
    fun B => LinearMap.ext fun x => transport_littleGroupRep_apply A B x

variable (A : SL(2, ℂ)) {k : Vector 3}

lemma transportEquiv_apply (x : PolarizationSpace k) :
    transportEquiv A k x = transport (rfl : toLorentzGroup A • k = _) x := rfl

lemma transportEquiv_symm_apply (x : PolarizationSpace (toLorentzGroup A • k)) :
    (transportEquiv A k).symm x = transport (inv_smul_smul (toLorentzGroup A) k) x := rfl

end Lorentz.Vector.PolarizationSpace
