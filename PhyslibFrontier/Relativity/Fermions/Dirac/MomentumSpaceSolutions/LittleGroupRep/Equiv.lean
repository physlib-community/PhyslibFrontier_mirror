/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Basic
public import PhyslibFrontier.Relativity.SL2C.LittleGroupConj
/-!

# The spin representations at two momenta of one orbit

## i. Overview

A free spin-1/2 particle of mass `m` and four-momentum `p` has its spin states in the solutions of
the Dirac equation in momentum space, `Fermion.Dirac.momentumSpaceSolutions c m p`. Here `c` is the
speed of light. The little group of `p` in `SL(2, ℂ)` acts on them by the spin representation
`Fermion.Dirac.littleGroupRep c m p`.

Take an `SL(2, ℂ)` matrix `A`, acting on Dirac spinors by `rep A`. Its Lorentz transformation
`toLorentzGroup A` moves `p` to `toLorentzGroup A • p`. The map `rep A` sends the solutions at `p`
onto the solutions at `toLorentzGroup A • p`. Conjugation by `A`, which is
`Lorentz.SL2C.littleGroupConj A p`, identifies the two little groups. With these two
identifications, the spin representations at the two momenta agree. This is the equivalence
`Fermion.Dirac.littleGroupRepEquiv c m A p`.

So the spin of the particle can be read off at any one momentum of an orbit. For nonzero mass, the
rest momentum is the natural choice, and the spin representation there is spin one-half.

## ii. Key results

- `Fermion.Dirac.littleGroupRepEquiv` : the spin representations at `p` and at
  `toLorentzGroup A • p` are equivalent through `rep A` and conjugation by `A`.
- `Fermion.Dirac.littleGroupRepEquiv_littleGroupRep_apply` : the equivalence intertwines a
  little-group matrix `B` at `p` with `A * B * A⁻¹` at the transformed momentum.

## iii. Table of contents

- A. The equivalence of the spin representations

## iv. References

* Wikipedia, Group action, section Fixed points and stabilizer subgroups, for the stabilizers of
  points in the same orbit being conjugate.
  <https://en.wikipedia.org/wiki/Group_action#Fixed_points_and_stabilizer_subgroups>.
  [ref: wikipedia_group_action]
* Steane, An introduction to spinors, section VI.A, for the Dirac equation in momentum space and
  its solutions. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups

variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector}

/-!

## A. The equivalence of the spin representations

-/

/-- The spin representations at two momenta of one orbit are equivalent. Take a particle of mass
`m`, with `c` the speed of light, and an `SL(2, ℂ)` matrix `A`. The map `rep A` sends the solutions
of the Dirac equation at the four-momentum `p` onto those at `toLorentzGroup A • p`. Through
conjugation by `A`, the little group of `p` acts on the second space. The map `rep A` intertwines
this action with the spin representation at `p`. -/
noncomputable def littleGroupRepEquiv (c : SpeedOfLight) (m : ℝ) (A : SL(2, ℂ))
    (p : Lorentz.Vector) :
    (littleGroupRep c m p).Equiv ((littleGroupRep c m (Lorentz.SL2C.toLorentzGroup A • p)).comp
      (Lorentz.SL2C.littleGroupConj A p).toMonoidHom) :=
  Representation.Equiv.mk
    { toFun u := ⟨rep A u, (rep_apply_mem_momentumSpaceSolutions_iff A).mpr u.2⟩
      map_add' u v := Subtype.ext (map_add (rep A) (u : Dirac) v)
      map_smul' a u := Subtype.ext (map_smul (rep A) a (u : Dirac))
      invFun v := ⟨rep A⁻¹ v, (rep_apply_mem_momentumSpaceSolutions_iff A).mp
        (by rw [rep.self_inv_apply]; exact v.2)⟩
      left_inv u := Subtype.ext (rep.inv_self_apply A u)
      right_inv v := Subtype.ext (rep.self_inv_apply A v) }
    fun B => LinearMap.ext fun u => Subtype.ext (coe_littleGroupRep_mul_mul_inv_apply A B u).symm

variable (A : SL(2, ℂ))

/-- The equivalence of spin representations sends a solution `u` at the four-momentum `p` to the
transformed Dirac spinor `rep A u`, with `A` the `SL(2, ℂ)` matrix. -/
@[simp]
lemma coe_littleGroupRepEquiv_apply (u : momentumSpaceSolutions c m p) :
    (littleGroupRepEquiv c m A p u : Dirac) = rep A u := rfl

/-- The inverse of the equivalence of spin representations sends a solution `v` at the
transformed momentum `toLorentzGroup A • p` to `rep A⁻¹ v`, with `A` the `SL(2, ℂ)` matrix. -/
@[simp]
lemma coe_littleGroupRepEquiv_symm_apply
    (v : momentumSpaceSolutions c m (Lorentz.SL2C.toLorentzGroup A • p)) :
    ((littleGroupRepEquiv c m A p).symm v : Dirac) = rep A⁻¹ v := rfl

/-- Transforming by the `SL(2, ℂ)` matrix `A` turns the action of a little-group matrix `B` of the
four-momentum `p` on a solution `u` into the action of `A * B * A⁻¹` on the transformed solution. -/
lemma littleGroupRepEquiv_littleGroupRep_apply
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup) (u : momentumSpaceSolutions c m p) :
    littleGroupRepEquiv c m A p (littleGroupRep c m p B u) =
      littleGroupRep c m _ (Lorentz.SL2C.littleGroupConj A p B) (littleGroupRepEquiv c m A p u) :=
  Representation.IntertwiningMap.isIntertwining _ _ (littleGroupRepEquiv c m A p).toIntertwiningMap
    B u

end Dirac

end Fermion
