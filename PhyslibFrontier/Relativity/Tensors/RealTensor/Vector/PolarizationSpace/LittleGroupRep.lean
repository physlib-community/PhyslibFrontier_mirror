/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# The spin representation of the little group on polarizations

## i. Overview

In Wigner's construction, a one-particle representation of the Poincaré group is built from an
orbit of four-momenta and a representation of the little group of one momentum `k` on that orbit.
For a vector particle, such as the photon or a massive vector boson, this representation acts on
the polarizations, `Lorentz.Vector.PolarizationSpace k`.

The little group of `k` in `SL(2, ℂ)` consists of the matrices `A` whose Lorentz transformation
`toLorentzGroup A` leaves `k` unchanged. Such a transformation keeps the Lorenz condition
`⟪k, ε⟫ₘ = 0`, since it keeps Minkowski products
(`Lorentz.SL2C.minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer`). It sends a gauge
mode, a multiple of `k`, to the same multiple of `k`. So it acts on the classes of polarizations,
by `[ε] ↦ [toLorentzGroup A • ε]`.
This is the spin representation `Lorentz.Vector.PolarizationSpace.littleGroupRep k`.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.littleGroupRep` : the action of the little group of a
  four-momentum on the polarizations.
- `Lorentz.Vector.PolarizationSpace.littleGroupRep_mk` : a little-group element acts on the class
  of a polarization by Lorentz transforming the polarization.

## iii. Table of contents

- A. The spin representation

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, for the little group of a four-momentum and the representations it
  induces. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. The "little group" of a reference momentum is introduced
  there. Its representation fixes that of the Poincaré group up to equivalence.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace Vector

namespace PolarizationSpace

open MatrixGroups SL2C

/-!

## A. The spin representation

-/

/-- The spin representation of the little group of the four-momentum `k` on the polarizations.
The little group here is the group of `SL(2, ℂ)` matrices `A` whose Lorentz transformation
`toLorentzGroup A` leaves `k` unchanged. Such a matrix sends the class of a polarization `ε` to the
class of `toLorentzGroup A • ε`. -/
noncomputable def littleGroupRep (k : Vector) :
    Representation ℝ ((MulAction.stabilizer (LorentzGroup.restricted 3) k).comap
      toRestrictedLorentzGroup) (PolarizationSpace k) :=
  Representation.quotient (Representation.subrepresentation
    (rep.comp (toLorentzGroup.comp (Subgroup.subtype
      ((MulAction.stabilizer (LorentzGroup.restricted 3) k).comap toRestrictedLorentzGroup))))
    (LinearMap.ker (minkowskiProduct k : Vector →ₗ[ℝ] ℝ)) fun A ε hε => by
      rw [Submodule.mem_comap, LinearMap.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, ContinuousLinearMap.coe_coe, rep_apply_eq_smul,
        minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer A.2]
      exact LinearMap.mem_ker.mp hε)
    ((ℝ ∙ k).comap (LinearMap.ker (minkowskiProduct k : Vector →ₗ[ℝ] ℝ)).subtype)
    fun A ε hε => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hε
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      rw [Submodule.subtype_apply] at ha
      simp only [Submodule.subtype_apply, Representation.subrepresentation_apply,
        LinearMap.restrict_apply, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
      rw [← ha, map_smul, rep_apply_eq_smul, toLorentzGroup_smul_eq_of_mem_comap_stabilizer A.2]

variable {k : Vector}

/-- A little-group element `A` sends the class of a polarization `ε` to the class of its Lorentz
transform `toLorentzGroup A • ε`. -/
lemma littleGroupRep_mk
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) k).comap toRestrictedLorentzGroup)
    {ε : Vector} (hε : ⟪k, ε⟫ₘ = 0) :
    littleGroupRep k A (mk k ε hε) = mk k (toLorentzGroup A.1 • ε)
      ((minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer A.2 ε).trans hε) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (rep_apply_eq_smul _ ε))

end PolarizationSpace

end Vector

end Lorentz
