/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Equiv
/-!

# The spin representations of a particle and its antiparticle

## i. Overview

A free spin-1/2 particle of mass `m` and four-momentum `p` has its spin states in the solutions of
the Dirac equation in momentum space, `Fermion.Dirac.momentumSpaceSolutions c m p`. Here `c` is the
speed of light. The little group of `p` in `SL(2, ℂ)` acts on them by the spin representation
`Fermion.Dirac.littleGroupRep c m p`. Take positive `m` and `p` on the positive-energy mass shell.
Then these solutions are the particle spinors `u(p)`.

The antiparticle spinors `v(p)` at the same four-momentum solve the momentum-space equation with
the opposite sign of the mass term. So they are the solutions for the mass parameter `-m`. The
antiparticle still has the positive physical mass `m`. Only the sign in its spinor equation
changes.

The chirality operator `γ⁵`, which is Physlib's `gamma5`, sends the solutions for the mass
parameter `m` onto those for `-m`. It squares to the identity, so it is its own inverse. It also
commutes with every spinor transformation induced by `SL(2, ℂ)`. So it is an equivalence of the
spin representations for the mass parameters `m` and `-m`, the equivalence
`Fermion.Dirac.littleGroupRepGamma5Equiv c m p`. For positive `m` and `p` on the positive-energy
mass shell, the particle and the antiparticle then carry the same spin. This equivalence is
compatible with moving along an orbit by `Fermion.Dirac.littleGroupRepEquiv`.

## ii. Key results

- `Fermion.Dirac.littleGroupRepGamma5Equiv` : the chirality operator `γ⁵` is an equivalence of the
  spin representations for the mass parameters `m` and `-m` at the same four-momentum.
- `Fermion.Dirac.littleGroupRepGamma5Equiv_littleGroupRep_apply` : the equivalence intertwines the
  action of every little-group matrix.
- `Fermion.Dirac.littleGroupRepGamma5Equiv_littleGroupRepEquiv_apply` : applying `γ⁵` and then
  moving along the orbit by an `SL(2, ℂ)` matrix is the same as doing these in the other order.

## iii. Table of contents

- A. The chirality operator as an equivalence of spin representations
- B. Compatibility with moving along an orbit

## iv. References

* Steane, An introduction to spinors, section VI.A, for the Dirac equation in momentum space and
  its solutions. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]
* Steane, An introduction to spinors, section VI, Table IV and the text after it, for the
  antiparticle solutions at rest. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.T4>.
  [ref: steane2013_spinors]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups

variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector}

/-!

## A. The chirality operator as an equivalence of spin representations

-/

/-- The chirality operator `γ⁵` makes the spin representations for the mass parameters `m` and `-m`
at the four-momentum `p` equivalent, with `c` the speed of light. It sends the solutions of the
momentum-space Dirac equation with mass term `m` onto those with the opposite sign of the mass
term. It commutes with the action of the little group of `p`. For positive `m` and `p` on the
positive-energy mass shell, these are the particle and the antiparticle spinors. -/
noncomputable def littleGroupRepGamma5Equiv (c : SpeedOfLight) (m : ℝ) (p : Lorentz.Vector) :
    (littleGroupRep c m p).Equiv (littleGroupRep c (-m) p) :=
  Representation.Equiv.mk
    { toFun u := ⟨gamma5 u, gamma5_apply_mem_momentumSpaceSolutions_neg_iff.mpr u.2⟩
      map_add' u v := Subtype.ext (map_add gamma5 (u : Dirac) v)
      map_smul' a u := Subtype.ext (map_smul gamma5 a (u : Dirac))
      invFun v := ⟨gamma5 v, gamma5_apply_mem_momentumSpaceSolutions_neg_iff.mp
        (by rw [gamma5_gamma5_apply]; exact v.2)⟩
      left_inv u := Subtype.ext (gamma5_gamma5_apply u)
      right_inv v := Subtype.ext (gamma5_gamma5_apply v) }
    fun B => by
      refine LinearMap.ext fun u => Subtype.ext ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        coe_littleGroupRep_apply]
      exact (LinearMap.congr_fun (rep_mul_gamma5_eq_gamma5_mul_rep B.1) (u : Dirac)).symm

/-- The equivalence of the spin representations for the mass parameters `m` and `-m` sends a
solution `u` at the four-momentum `p` to `γ⁵ u`, with `γ⁵` the chirality operator. -/
@[simp]
lemma coe_littleGroupRepGamma5Equiv_apply (u : momentumSpaceSolutions c m p) :
    (littleGroupRepGamma5Equiv c m p u : Dirac) = gamma5 u := rfl

/-- The inverse of the equivalence of the spin representations for the mass parameters `m` and
`-m` sends a solution `v` for the mass parameter `-m` to `γ⁵ v`, with `γ⁵` the chirality
operator. -/
@[simp]
lemma coe_littleGroupRepGamma5Equiv_symm_apply (v : momentumSpaceSolutions c (-m) p) :
    ((littleGroupRepGamma5Equiv c m p).symm v : Dirac) = gamma5 v := rfl

/-- Acting with a little-group matrix `B` on a solution `u` at the four-momentum `p` and then
applying the chirality operator `γ⁵` gives the same result as applying `γ⁵` first and then `B`. -/
lemma littleGroupRepGamma5Equiv_littleGroupRep_apply
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup) (u : momentumSpaceSolutions c m p) :
    littleGroupRepGamma5Equiv c m p (littleGroupRep c m p B u) =
      littleGroupRep c (-m) p B (littleGroupRepGamma5Equiv c m p u) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (littleGroupRepGamma5Equiv c m p).toIntertwiningMap B u

/-!

## B. Compatibility with moving along an orbit

-/

/-- Applying the chirality operator `γ⁵` to a solution `u` at the four-momentum `p` commutes with
transporting it along the orbit by an `SL(2, ℂ)` matrix `A`. -/
lemma littleGroupRepGamma5Equiv_littleGroupRepEquiv_apply (A : SL(2, ℂ))
    (u : momentumSpaceSolutions c m p) :
    littleGroupRepGamma5Equiv c m _ (littleGroupRepEquiv c m A p u) =
      littleGroupRepEquiv c (-m) A p (littleGroupRepGamma5Equiv c m p u) :=
  Subtype.ext (LinearMap.congr_fun (rep_mul_gamma5_eq_gamma5_mul_rep A) (u : Dirac)).symm

end Dirac

end Fermion
