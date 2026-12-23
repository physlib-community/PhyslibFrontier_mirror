/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.GammaMatrices
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum
/-!

# Momentum-space solutions of the Dirac equation

## i. Overview

A free spin-1/2 particle of mass `m` and four-momentum `p` is described by a plane wave whose
Dirac spinor `u` solves the Dirac equation in momentum space, `p̸ u = m c u`, with `c` the speed
of light. Here the slash `p̸` is Physlib's `Fermion.Dirac.gammaMatrix p`, and the time component
of `p` is the energy divided by `c`. These spinors are the `u(p)` of the textbooks. They form the
complex vector space `Fermion.Dirac.momentumSpaceSolutions c m p`.

Squaring the slash gives `p̸ p̸ = ⟪p, p⟫ₘ`. So the equation has nonzero solutions only on the mass
shell, where `⟪p, p⟫ₘ` is the square of the product of the mass and the speed of light.

The equation is Lorentz covariant. An `SL(2, ℂ)` matrix `A` acts on Dirac spinors by `rep A`,
and on four-momenta by the Lorentz transformation `toLorentzGroup A`. It sends the solutions at `p`
onto the solutions at the transformed momentum. In particular, an `SL(2, ℂ)` matrix whose Lorentz
transformation leaves `p` unchanged maps the solutions at `p` to themselves. These matrices form
the little group of `p` in `SL(2, ℂ)`. Its action on the solutions is the spin representation of
the little group, which the induced representation of the Poincaré group needs.

At rest, the slash of the four-momentum is `m c` times the time gamma matrix. That matrix exchanges
the left-handed and dual right-handed components. For nonzero mass, a solution at rest is therefore
a Dirac spinor whose two Weyl components have the same coordinates. It is determined by its
left-handed spinor, so the solutions at rest form a copy of the left-handed Weyl spinors. They
have dimension two: the two spin states of a massive spin-1/2 particle. Every momentum on the
positive-energy mass shell is a Lorentz transform of the rest momentum, so the solutions there
have dimension two as well.

Taking a negative mass parameter `-m` gives the equation `p̸ v = -m c v` of the textbook spinors
`v(p)`, which describe antiparticles.

## ii. Key results

- `Fermion.Dirac.momentumSpaceSolutions` : the solutions of the Dirac equation in momentum space.
- `Fermion.Dirac.minkowskiProduct_self_eq_of_mem_momentumSpaceSolutions` : a nonzero solution only
  exists on the mass shell.
- `Fermion.Dirac.map_rep_momentumSpaceSolutions` : Lorentz covariance of the solutions.
- `Fermion.Dirac.rep_apply_mem_momentumSpaceSolutions_of_smul_eq` : an `SL(2, ℂ)` matrix whose
  Lorentz transformation takes one four-momentum to another carries the solutions along.
- `Fermion.Dirac.rep_apply_mem_momentumSpaceSolutions_of_mem_comap_stabilizer` : an `SL(2, ℂ)`
  matrix whose Lorentz transformation leaves the four-momentum unchanged maps the solutions to
  themselves.
- `Fermion.Dirac.mem_momentumSpaceSolutions_restMomentum_iff` : at rest, the two Weyl components
  of a solution have the same coordinates.
- `Fermion.Dirac.momentumSpaceSolutionsRestMomentumEquiv` : the solutions at rest are the
  left-handed Weyl spinors.
- `Fermion.Dirac.finrank_momentumSpaceSolutions_of_mem_massShell` : on the positive-energy mass
  shell the solutions form a space of dimension two.

## iii. Table of contents

- A. The solutions in momentum space
- B. The mass shell condition
- C. Lorentz covariance
- D. Solutions at rest
- E. Two spin states

## iv. References

* Steane, An introduction to spinors, section VI.A, for the Dirac equation in momentum space and
  the condition on the Weyl components at rest.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, for the spinors
  `u(p)` and `v(p)`. [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector
open scoped Lorentz.Vector

/-!

## A. The solutions in momentum space

-/

/-- The solutions of the Dirac equation in momentum space for a particle of mass `m` and
four-momentum `p`, with `c` the speed of light. They are the Dirac spinors `u` with `p̸ u = m c u`,
where the slash `p̸` is `gammaMatrix p`. A plane wave with spinor amplitude `u` solves the Dirac
equation precisely when `u` is in this space. -/
noncomputable def momentumSpaceSolutions (c : SpeedOfLight) (m : ℝ) (p : Lorentz.Vector) :
    Submodule ℂ Dirac :=
  LinearMap.ker (gammaMatrix p - ((m * c.val : ℝ) : ℂ) • 1)

variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector} {u : Dirac}

/-- A Dirac spinor `u` is a solution at the four-momentum `p` when `p̸ u = m c u`, for the mass `m`
and the speed of light `c`. Here the slash `p̸` is `gammaMatrix p`. -/
lemma mem_momentumSpaceSolutions_iff :
    u ∈ momentumSpaceSolutions c m p ↔ gammaMatrix p u = ((m * c.val : ℝ) : ℂ) • u := by
  rw [momentumSpaceSolutions, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero]

/-!

## B. The mass shell condition

-/

/-- A nonzero solution of the Dirac equation at the four-momentum `p` exists only on the mass
shell: `⟪p, p⟫ₘ` is then the square of the product of the mass and the speed of light. This
follows by applying `gammaMatrix p` twice, since its square is `⟪p, p⟫ₘ` times the identity. -/
lemma minkowskiProduct_self_eq_of_mem_momentumSpaceSolutions
    (hu : u ∈ momentumSpaceSolutions c m p) (hu0 : u ≠ 0) : ⟪p, p⟫ₘ = (m * c.val) ^ 2 := by
  rw [mem_momentumSpaceSolutions_iff] at hu
  have h := congrArg (fun f => f u) (gammaMatrix_mul_self p)
  simp only [mul_apply_eq_comp, hu, map_smul, LinearMap.smul_apply, one_apply_eq_self,
    smul_smul, ← Complex.coe_smul, ← Complex.ofReal_mul] at h
  rw [sq]
  exact_mod_cast (smul_left_injective ℂ hu0 h).symm

/-- Off the mass shell, the Dirac equation in momentum space has only the zero solution. -/
lemma momentumSpaceSolutions_eq_bot (hp : ⟪p, p⟫ₘ ≠ (m * c.val) ^ 2) :
    momentumSpaceSolutions c m p = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hu =>
    by_contra fun hu0 => hp (minkowskiProduct_self_eq_of_mem_momentumSpaceSolutions hu hu0)

/-!

## C. Lorentz covariance

-/

/-- Lorentz covariance of the Dirac equation in momentum space. For an `SL(2, ℂ)` matrix `A`, the
transformed spinor `rep A u` solves the equation at the transformed momentum
`toLorentzGroup A • p` exactly when the spinor `u` solves it at the momentum `p`. -/
lemma rep_apply_mem_momentumSpaceSolutions_iff (A : SL(2, ℂ)) :
    rep A u ∈ momentumSpaceSolutions c m (Lorentz.SL2C.toLorentzGroup A • p) ↔
      u ∈ momentumSpaceSolutions c m p := by
  rw [mem_momentumSpaceSolutions_iff, mem_momentumSpaceSolutions_iff, gammaMatrix_rep_apply,
    ← map_smul, (rep.apply_bijective A).injective.eq_iff]

/-- An `SL(2, ℂ)` matrix `A` maps the solutions at the four-momentum `p`, through `rep A`, onto
the solutions at the transformed momentum `toLorentzGroup A • p`. -/
lemma map_rep_momentumSpaceSolutions (A : SL(2, ℂ)) :
    (momentumSpaceSolutions c m p).map (rep A) =
      momentumSpaceSolutions c m (Lorentz.SL2C.toLorentzGroup A • p) := by
  ext v
  refine ⟨?_, fun hv => ⟨rep A⁻¹ v, ?_, rep.self_inv_apply A v⟩⟩
  · rintro ⟨u, hu, rfl⟩
    exact (rep_apply_mem_momentumSpaceSolutions_iff A).mpr hu
  · rw [SetLike.mem_coe, ← rep_apply_mem_momentumSpaceSolutions_iff A, rep.self_inv_apply]
    exact hv

/-- Suppose the Lorentz transformation of an `SL(2, ℂ)` matrix `A` takes the four-momentum `p` to
the four-momentum `k`. Then `rep A` maps the solutions at `p` to solutions at `k`. This is how a
standard Lorentz transformation carries the spin states at a reference momentum to any momentum
on its orbit. -/
lemma rep_apply_mem_momentumSpaceSolutions_of_smul_eq {A : SL(2, ℂ)} {k : Lorentz.Vector}
    (hA : Lorentz.SL2C.toRestrictedLorentzGroup A • p = k)
    (hu : u ∈ momentumSpaceSolutions c m p) : rep A u ∈ momentumSpaceSolutions c m k := by
  rw [Subgroup.smul_def, Lorentz.SL2C.coe_toRestrictedLorentzGroup] at hA
  simpa only [hA] using (rep_apply_mem_momentumSpaceSolutions_iff A).mpr hu

/-- An `SL(2, ℂ)` matrix `A` whose Lorentz transformation `toLorentzGroup A` leaves the
four-momentum `p` unchanged maps the solutions at `p` to solutions at `p`. -/
lemma rep_apply_mem_momentumSpaceSolutions_of_mem_comap_stabilizer {A : SL(2, ℂ)}
    (hA : A ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (hu : u ∈ momentumSpaceSolutions c m p) : rep A u ∈ momentumSpaceSolutions c m p := by
  have hp : Lorentz.SL2C.toLorentzGroup A • p = p := by
    rw [← Lorentz.SL2C.coe_toRestrictedLorentzGroup, ← Subgroup.smul_def]
    exact hA
  simpa only [hp] using (rep_apply_mem_momentumSpaceSolutions_iff A).mpr hu

/-!

## D. Solutions at rest

-/

/-- For nonzero mass, a Dirac spinor solves the Dirac equation at the rest momentum exactly when
its left-handed and dual right-handed components have the same coordinates. -/
lemma mem_momentumSpaceSolutions_restMomentum_iff (hm : m ≠ 0) :
    u ∈ momentumSpaceSolutions c m (restMomentum c m) ↔ u.left.val = u.dualRight.val := by
  obtain ⟨⟨ψ⟩, ⟨χ⟩⟩ := u
  rw [mem_momentumSpaceSolutions_iff, restMomentum_eq_smul_basis, map_smul, gammaMatrix_basis,
    minkowskiMatrix.inl_0_inl_0, one_smul, LinearMap.smul_apply, gamma_inl_zero_apply,
    ← Complex.coe_smul, (smul_right_injective Dirac
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hm c.pos.ne'))).eq_iff]
  simp only [Dirac.mk.injEq, LeftHandedWeyl.mk.injEq, DualRightHandedWeyl.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- For nonzero mass, the solutions of the Dirac equation at the rest momentum are the left-handed
Weyl spinors. A solution is sent to its left-handed component. A left-handed spinor is sent back to
the Dirac spinor whose dual right-handed component has the same coordinates. -/
noncomputable def momentumSpaceSolutionsRestMomentumEquiv (c : SpeedOfLight) (hm : m ≠ 0) :
    momentumSpaceSolutions c m (restMomentum c m) ≃ₗ[ℂ] LeftHandedWeyl where
  toFun u := u.1.left
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨⟨ψ, ⟨ψ.val⟩⟩, (mem_momentumSpaceSolutions_restMomentum_iff hm).mpr rfl⟩
  left_inv u := by
    obtain ⟨⟨ψ, ⟨χ⟩⟩, hu⟩ := u
    obtain rfl : ψ.val = χ := (mem_momentumSpaceSolutions_restMomentum_iff hm).mp hu
    rfl
  right_inv _ := rfl

/-- The left-handed Weyl spinor of a solution at rest is its left-handed component. -/
@[simp]
lemma momentumSpaceSolutionsRestMomentumEquiv_apply (hm : m ≠ 0)
    (u : momentumSpaceSolutions c m (restMomentum c m)) :
    momentumSpaceSolutionsRestMomentumEquiv c hm u = u.1.left := rfl

/-- The solution at rest built from a left-handed Weyl spinor has that spinor as its left-handed
component, and a dual right-handed component with the same coordinates. -/
@[simp]
lemma coe_momentumSpaceSolutionsRestMomentumEquiv_symm_apply (hm : m ≠ 0) (ψ : LeftHandedWeyl) :
    ((momentumSpaceSolutionsRestMomentumEquiv c hm).symm ψ : Dirac) = ⟨ψ, ⟨ψ.val⟩⟩ := rfl

/-!

## E. Two spin states

-/

/-- For nonzero mass, the solutions of the Dirac equation at the rest momentum form a space of
dimension two, one dimension for each spin state. -/
lemma finrank_momentumSpaceSolutions_restMomentum (hm : m ≠ 0) :
    Module.finrank ℂ (momentumSpaceSolutions c m (restMomentum c m)) = 2 := by
  rw [(momentumSpaceSolutionsRestMomentumEquiv c hm).finrank_eq, LeftHandedWeyl.finrank_eq_two]

/-- For positive mass, the solutions of the Dirac equation at every four-momentum `p` on the
positive-energy mass shell form a space of dimension two. The momentum `p` is a Lorentz transform
of the rest momentum, and the transformation maps the solutions at rest onto those at `p`. -/
lemma finrank_momentumSpaceSolutions_of_mem_massShell (hm : 0 < m) (hp : p ∈ massShell c m) :
    Module.finrank ℂ (momentumSpaceSolutions c m p) = 2 := by
  rw [massShell_eq_orbit_restMomentum hm, MulAction.mem_orbit_iff] at hp
  obtain ⟨Λ, rfl⟩ := hp
  obtain ⟨A, rfl⟩ := Lorentz.SL2C.toRestrictedLorentzGroup_surjective Λ
  rw [Subgroup.smul_def, Lorentz.SL2C.coe_toRestrictedLorentzGroup,
    ← map_rep_momentumSpaceSolutions,
    ← (Submodule.equivMapOfInjective _ (rep.apply_bijective A).injective _).finrank_eq,
    finrank_momentumSpaceSolutions_restMomentum hm.ne']

end Dirac

end Fermion
