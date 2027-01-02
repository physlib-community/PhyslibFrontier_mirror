/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.ParityConjugation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# Parity on the lifted little group

## i. Overview

Parity reverses the momentum of a particle. In Wigner's construction the spin of a particle is
described by a representation of the lifted little group of a reference momentum `q`. This group
consists of the `SL(2, ℂ)` matrices whose Lorentz transformation leaves `q` unchanged. Parity
conjugation
`Lorentz.SL2C.parityConjugation` sends this group to the lifted little group of the reversed
momentum `parity • q`. To come back to the little group of `q`, first conjugate by an `SL(2, ℂ)`
matrix `J` whose Lorentz transformation takes `q` to `parity • q`.

This gives the automorphism `X ↦ parityConjugation (J * X * J⁻¹)` of the lifted little group of
`q`, here `Lorentz.SL2C.parityLittleGroupEquiv J hJ`. Parity sends a spin representation `D` of the
little group to `D` composed with it. For a massless particle moving along the z axis, `J` can be
the lift of the rotation by `π` about the y axis. The automorphism then reverses the helicity.

The automorphism is continuous, so it keeps continuous spin representations continuous. For a
massive particle at rest, parity leaves the momentum unchanged and `J` can be the identity. The
little group is then `SU(2)`, the lifts of rotations, which parity conjugation fixes. So the
automorphism is the identity and parity keeps the spin of a massive particle.

## ii. Key results

- `Lorentz.SL2C.parityLittleGroupEquiv` : the automorphism `X ↦ parityConjugation (J * X * J⁻¹)`
  of the lifted little group of `q`.
- `Lorentz.SL2C.coe_parityLittleGroupEquiv_apply` : its value on a little-group matrix.
- `Lorentz.SL2C.coe_parityLittleGroupEquiv_symm_apply` : the value of its inverse on a
  little-group matrix.
- `Lorentz.SL2C.continuous_parityLittleGroupEquiv` : it is continuous.
- `Lorentz.SL2C.continuous_comp_parityLittleGroupEquiv_apply` : composed with it, a continuous
  spin representation stays continuous.
- `Lorentz.SL2C.parityLittleGroupEquiv_one_restMomentum` : for a massive particle at rest it is
  the identity.

## iii. Table of contents

- A. Parity on the lifted little group
- B. Massive particles

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of parity on massive
  and massless one-particle states, where the rotation by `π` about the y axis brings the reversed
  momentum of a massless particle back to the z axis. [ref: weinberg1995_qft1]
* Wikipedia, Group action, section Fixed points and stabilizer subgroups, for the stabilizers of
  points in the same orbit being conjugate.
  <https://en.wikipedia.org/wiki/Group_action#Fixed_points_and_stabilizer_subgroups>.
  [ref: wikipedia_group_action]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups

/-!

## A. Parity on the lifted little group

-/

/-- Parity on the lifted little group of the reference momentum `q`. Here `J` is an `SL(2, ℂ)`
matrix whose Lorentz transformation takes `q` to its parity transform. A matrix `X` of the little
group is sent to `parityConjugation (J * X * J⁻¹)`, the parity conjugate of `X` moved to the
reversed momentum. -/
noncomputable def parityLittleGroupEquiv {q : Lorentz.Vector 3} (J : SL(2, ℂ))
    (hJ : toLorentzGroup J • q = (LorentzGroup.parity : LorentzGroup 3) • q) :
    (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap toRestrictedLorentzGroup ≃*
      (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap toRestrictedLorentzGroup where
  toFun X := ⟨parityConjugation (J * X * J⁻¹), by
    have h := parityConjugation_mem_comap_stabilizer (hJ ▸ mul_mul_inv_mem_comap_stabilizer X.2)
    rwa [LorentzGroup.parity_smul_parity_smul] at h⟩
  invFun Y := ⟨J⁻¹ * parityConjugation Y * J, inv_mul_mul_mem_comap_stabilizer (hJ ▸
    parityConjugation_mem_comap_stabilizer Y.2)⟩
  left_inv X := Subtype.ext (by
    simp only [parityConjugation_parityConjugation]
    group)
  right_inv Y := Subtype.ext (by
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one,
      parityConjugation_parityConjugation])
  map_mul' X X' := Subtype.ext (by
    simp only [Subgroup.coe_mul, ← map_mul]
    congr 1
    group)

variable {q : Lorentz.Vector 3} (J : SL(2, ℂ))
  (hJ : toLorentzGroup J • q = (LorentzGroup.parity : LorentzGroup 3) • q)

@[simp]
lemma coe_parityLittleGroupEquiv_apply
    (X : (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap toRestrictedLorentzGroup) :
    (parityLittleGroupEquiv J hJ X : SL(2, ℂ)) = parityConjugation (J * X * J⁻¹) := rfl

@[simp]
lemma coe_parityLittleGroupEquiv_symm_apply
    (Y : (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap toRestrictedLorentzGroup) :
    ((parityLittleGroupEquiv J hJ).symm Y : SL(2, ℂ)) = J⁻¹ * parityConjugation Y * J := rfl

/-- Parity on the lifted little group depends continuously on the little-group matrix. -/
lemma continuous_parityLittleGroupEquiv : Continuous (parityLittleGroupEquiv J hJ) :=
  (continuous_parityConjugation.comp ((continuous_const.mul continuous_subtypeVal).mul
    continuous_const)).subtype_mk _

/-- A continuous spin representation `D` on the space `E` stays continuous after composing it
with parity on the lifted little group. -/
lemma continuous_comp_parityLittleGroupEquiv_apply {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℂ E] (D : Representation ℂ
      ((MulAction.stabilizer (LorentzGroup.restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2) :
    Continuous fun x : (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap
      toRestrictedLorentzGroup × E => D.comp (parityLittleGroupEquiv J hJ).toMonoidHom x.1 x.2 :=
  hD.comp ((continuous_parityLittleGroupEquiv J hJ).prodMap continuous_id)

/-!

## B. Massive particles

-/

/-- Parity on the lifted little group of a massive particle at rest is the identity, when the
`SL(2, ℂ)` matrix taking the rest momentum to its parity transform is chosen to be the identity. -/
lemma parityLittleGroupEquiv_one_restMomentum {c : SpeedOfLight} {m : ℝ} (hm : m ≠ 0)
    (hJ : toLorentzGroup 1 • (Lorentz.Vector.restMomentum c m : Lorentz.Vector 3) =
      (LorentzGroup.parity : LorentzGroup 3) • Lorentz.Vector.restMomentum c m) :
    parityLittleGroupEquiv 1 hJ = MulEquiv.refl _ :=
  MulEquiv.ext fun X => Subtype.ext (by
    rw [coe_parityLittleGroupEquiv_apply, one_mul, inv_one, mul_one, MulEquiv.refl_apply]
    exact parityConjugation_of_mem_specialUnitaryGroup
      ((Lorentz.Vector.mem_comap_stabilizer_restMomentum_iff hm X).1 X.2))

end SL2C

end Lorentz
