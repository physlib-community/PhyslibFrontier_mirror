/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.Basic
/-!

# Conjugation of little groups in `SL(2, ℂ)`

## i. Overview

The little group of a four-momentum `p` in `SL(2, ℂ)` consists of the matrices whose Lorentz
transformation leaves `p` unchanged. In Lean it is
`(MulAction.stabilizer (LorentzGroup.restricted 3) p).comap toRestrictedLorentzGroup`.

Take an `SL(2, ℂ)` matrix `A`. Its Lorentz transformation `toLorentzGroup A` moves `p` to another
momentum `toLorentzGroup A • p` on the same orbit. Conjugation `B ↦ A * B * A⁻¹` sends the little
group of `p` onto the little group of `toLorentzGroup A • p`. Conjugation by `A⁻¹` sends it back.
So the little groups of all momenta on one orbit are isomorphic. In Wigner's construction, the
spin is described by a representation of the little group of one reference momentum. So any
momentum of the orbit can serve as the reference.

This isomorphism is `Lorentz.SL2C.littleGroupConj A p`. It is used to compare the spin
representations at two momenta of one orbit.

## ii. Key results

- `Lorentz.SL2C.littleGroupConj` : conjugation by `A` as an isomorphism of the little group of `p`
  with the little group of `toLorentzGroup A • p`.
- `Lorentz.SL2C.coe_littleGroupConj_apply` : the isomorphism sends `B` to `A * B * A⁻¹`.
- `Lorentz.SL2C.coe_littleGroupConj_symm_apply` : its inverse sends `C` to `A⁻¹ * C * A`.

## iii. Table of contents

- A. Conjugation of little groups

## iv. References

* Wikipedia, Group action, section Fixed points and stabilizer subgroups, for the stabilizers of
  points in the same orbit being conjugate.
  <https://en.wikipedia.org/wiki/Group_action#Fixed_points_and_stabilizer_subgroups>.
  [ref: wikipedia_group_action]
* E. P. Wigner, On unitary representations of the inhomogeneous Lorentz group, Annals of
  Mathematics 40 (1939), section 6, part B, p. 190, where the little group of a reference
  momentum is introduced.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups

/-!

## A. Conjugation of little groups

-/

/-- Conjugation by an `SL(2, ℂ)` matrix `A`, as an isomorphism from the little group of the
four-momentum `p` to the little group of the transformed momentum `toLorentzGroup A • p`. A matrix
`B` whose Lorentz transformation leaves `p` unchanged is sent to `A * B * A⁻¹`. -/
noncomputable def littleGroupConj (A : SL(2, ℂ)) (p : Lorentz.Vector 3) :
    (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap toRestrictedLorentzGroup ≃*
      (MulAction.stabilizer (LorentzGroup.restricted 3) (toLorentzGroup A • p)).comap
        toRestrictedLorentzGroup where
  toFun B := ⟨A * B * A⁻¹, mul_mul_inv_mem_comap_stabilizer B.2⟩
  invFun C := ⟨A⁻¹ * C * A, inv_mul_mul_mem_comap_stabilizer C.2⟩
  left_inv B := Subtype.ext (by group)
  right_inv C := Subtype.ext (by group)
  map_mul' B B' := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

variable (A : SL(2, ℂ)) {p : Lorentz.Vector 3}

/-- Conjugation by the `SL(2, ℂ)` matrix `A` sends a little-group matrix `B` of the four-momentum
`p` to `A * B * A⁻¹`. -/
@[simp]
lemma coe_littleGroupConj_apply
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap toRestrictedLorentzGroup) :
    (littleGroupConj A p B : SL(2, ℂ)) = A * B * A⁻¹ := rfl

/-- The inverse of conjugation by the `SL(2, ℂ)` matrix `A` sends a little-group matrix `C` of the
transformed four-momentum `toLorentzGroup A • p` to `A⁻¹ * C * A`. -/
@[simp]
lemma coe_littleGroupConj_symm_apply
    (C : (MulAction.stabilizer (LorentzGroup.restricted 3) (toLorentzGroup A • p)).comap
      toRestrictedLorentzGroup) :
    ((littleGroupConj A p).symm C : SL(2, ℂ)) = A⁻¹ * C * A := rfl

end SL2C

end Lorentz
