/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.Basic
public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
/-!

# The spin representation of the little group on Dirac spinors

## i. Overview

In Wigner's construction, a one-particle representation of the Poincaré group is built from two
pieces of data. One is an orbit of four-momenta. The other is a representation of the little
group of one momentum on that orbit, which describes the spin. For a free spin-1/2 particle of
mass `m` and four-momentum `p`, this spin space is the space of Dirac spinors solving the Dirac
equation in momentum space, `Fermion.Dirac.momentumSpaceSolutions c m p`, with `c` the speed of
light.

The little group of `p` in `SL(2, ℂ)` consists of the matrices whose Lorentz transformation leaves
`p` unchanged. They act on Dirac spinors by Physlib's `Fermion.Dirac.rep`, and map the solutions
at `p` to themselves. This action is the spin representation `Fermion.Dirac.littleGroupRep c m p`.
It is the representation of the little group that the induced representation of the Poincaré
group, `Lorentz.ISL2C.inducedRepresentation`, takes as input.

At rest, and for nonzero mass, the little group is `SU(2)`. A solution at rest is determined by its
left-handed Weyl spinor, by `Fermion.Dirac.momentumSpaceSolutionsRestMomentumEquiv`. This map
intertwines the spin representation with the action `Fermion.LeftHandedWeyl.rep` of `SU(2)` on
left-handed Weyl spinors, the two-dimensional representation of spin one-half. It is irreducible:
no subspace of the two spin states other than zero and the whole space is mapped to itself by
every rotation. Physically, the two spin states of a massive Dirac particle at rest form one
multiplet of spin one-half.

The spin representations at different momenta are related by Lorentz transformations. An
`SL(2, ℂ)` matrix `A` sends the solutions at `p` to the solutions at the transformed momentum
`toLorentzGroup A • p`. It conjugates the little group of `p` to that of the transformed momentum,
and `rep A` intertwines the two spin representations. Every momentum on the positive-energy mass
shell is a Lorentz transform of the rest momentum, so the spin representation there is a copy of
the one at rest.

For a massless particle the picture changes. Take a particle of nonzero energy `E` moving along
the z axis, with four-momentum `masslessMomentum c E 2`. Its little group in `SL(2, ℂ)` consists
of the matrices `!![star w, 0; z, w]`, where `w` is the helicity phase
`Lorentz.Vector.helicityPhase`. A massless solution has a left-handed part along the spin-down
spinor and a right-handed part along the spin-up spinor. The little group multiplies the first by
`w` and the second by `star w`, and the null rotations act trivially. A state of helicity `λ`
picks up the phase `exp(-I λ θ)` under the rotation by the angle `θ` about the direction of
motion, where `I` is the imaginary unit. So a solution of chirality `s`, with `γ⁵ u = s u`,
carries the helicity representation `Lorentz.Vector.helicityRepresentation` for `-s`, of helicity
`s / 2`. For a massless Dirac particle the helicity is half the chirality: the left-handed state
has helicity `-1 / 2` and the right-handed state `1 / 2`.

## ii. Key results

- `Fermion.Dirac.littleGroupRep` : the spin representation of the little group of a four-momentum
  on the solutions of the Dirac equation there.
- `Fermion.Dirac.momentumSpaceSolutionsRestMomentumEquiv_littleGroupRep_apply` : at rest, the
  spin representation is the action of `SU(2)` on left-handed Weyl spinors.
- `Fermion.Dirac.isIrreducible_littleGroupRep_restMomentum` : at rest, the spin representation is
  irreducible.
- `Fermion.Dirac.coe_littleGroupRep_mul_mul_inv_apply` : Lorentz transformations relate the spin
  representations at different four-momenta.
- `Fermion.Dirac.coe_littleGroupRep_masslessMomentum_apply` : the massless little group acts on
  the massless solutions by the helicity phase and its complex conjugate.
- `Fermion.Dirac.coe_littleGroupRep_masslessMomentum_apply_of_gamma5_apply_eq` : a massless
  solution of chirality `s` has helicity `s / 2`.

## iii. Table of contents

- A. The spin representation
- B. Spin one-half at rest
- C. Lorentz covariance
- D. Massless solutions: helicity and chirality

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, for the little group of a massive particle and its representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Steane, An introduction to spinors, section VI.A, for the solutions of the Dirac equation at
  rest and their two spin states.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, for the spinors
  `u(p)` at rest and their rotation as spin one-half. [ref: peskin_schroeder_qft]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, for the helicity representations of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Wikipedia, Weyl equation, subsection Helicity, for the left-handed massless spinor having
  helicity `-1 / 2` and the right-handed one `1 / 2`.
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector Complex
open scoped Lorentz.Vector

/-!

## A. The spin representation

-/

/-- The spin representation of the little group of the four-momentum `p`. The little group here
is the group of `SL(2, ℂ)` matrices whose Lorentz transformation leaves `p` unchanged. Such a
matrix acts on the solutions of the Dirac equation at `p`, for the mass `m` and the speed of light
`c`, through the action `rep` on Dirac spinors. -/
noncomputable def littleGroupRep (c : SpeedOfLight) (m : ℝ) (p : Lorentz.Vector) :
    Representation ℂ ((MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup) (momentumSpaceSolutions c m p) :=
  Subrepresentation.toRepresentation (ρ := rep.comp (Subgroup.subtype _))
    ⟨momentumSpaceSolutions c m p, fun A _ hu =>
      rep_apply_mem_momentumSpaceSolutions_of_mem_comap_stabilizer A.2 hu⟩

variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector}

/-- A little-group matrix acts on a solution of the Dirac equation as on any Dirac spinor. -/
@[simp]
lemma coe_littleGroupRep_apply
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c m p) :
    (littleGroupRep c m p A u : Dirac) = rep A u := rfl

/-!

## B. Spin one-half at rest

-/

/-- For nonzero mass, the spin representation at the rest momentum is the action of the little
group on left-handed Weyl spinors. By `mem_comap_stabilizer_restMomentum_iff` this little group is
`SU(2)`. The map `momentumSpaceSolutionsRestMomentumEquiv`, which sends a solution at rest to its
left-handed component, intertwines the two actions. -/
lemma momentumSpaceSolutionsRestMomentumEquiv_littleGroupRep_apply (hm : m ≠ 0)
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (restMomentum c m)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c m (restMomentum c m)) :
    momentumSpaceSolutionsRestMomentumEquiv c hm (littleGroupRep c m _ A u) =
      LeftHandedWeyl.rep A (momentumSpaceSolutionsRestMomentumEquiv c hm u) := rfl

/-- For nonzero mass, the spin representation at the rest momentum is irreducible: the two spin
states at rest form a single multiplet of spin one-half. Through
`momentumSpaceSolutionsRestMomentumEquiv`, a subspace of solutions mapped to itself by the little
group becomes a subspace of left-handed Weyl spinors mapped to itself by `SU(2)`. That is zero or
everything, by
`LeftHandedWeyl.eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem`. -/
lemma isIrreducible_littleGroupRep_restMomentum (hm : m ≠ 0) :
    (littleGroupRep c m (restMomentum c m)).IsIrreducible := by
  set e := momentumSpaceSolutionsRestMomentumEquiv c hm
  have : Nontrivial (momentumSpaceSolutions c m (restMomentum c m)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ)
      (by rw [finrank_momentumSpaceSolutions_restMomentum hm]; omega)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => ?_ }
  have hP : ∀ M : SL(2, ℂ), M.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      ∀ ψ ∈ W.toSubmodule.comap e.symm.toLinearMap,
        LeftHandedWeyl.rep M ψ ∈ W.toSubmodule.comap e.symm.toLinearMap := by
    intro M hM ψ hψ
    have h := momentumSpaceSolutionsRestMomentumEquiv_littleGroupRep_apply hm
      ⟨M, (mem_comap_stabilizer_restMomentum_iff hm M).mpr hM⟩ (e.symm ψ)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, (e.symm_apply_eq).mpr h.symm]
    exact W.apply_mem_toSubmodule _ hψ
  refine
    (LeftHandedWeyl.eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem _ hP).imp
      (fun h => ?_) fun h => ?_ <;> refine Subrepresentation.toSubmodule_injective ?_
  · refine (Submodule.eq_bot_iff _).mpr fun u hu => (map_eq_zero_iff e e.injective).mp ?_
    have hu' : e u ∈ W.toSubmodule.comap e.symm.toLinearMap := by simpa using hu
    rwa [h, Submodule.mem_bot] at hu'
  · refine Submodule.eq_top_iff'.mpr fun u => ?_
    simpa using (Submodule.eq_top_iff'.mp h) (e u)

/-!

## C. Lorentz covariance

-/

/-- Lorentz transformations relate the spin representations at different four-momenta. Take an
`SL(2, ℂ)` matrix `A`, a little-group matrix `B` of the four-momentum `p`, and a solution `u` at
`p`. The conjugate `A * B * A⁻¹` is in the little group of the transformed momentum
`toLorentzGroup A • p`, and `rep A u` is a solution there. Acting with the conjugate on `rep A u`
gives `rep A` applied to the action of `B` on `u`. -/
lemma coe_littleGroupRep_mul_mul_inv_apply (A : SL(2, ℂ))
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup) (u : momentumSpaceSolutions c m p) :
    (littleGroupRep c m (Lorentz.SL2C.toLorentzGroup A • p)
        ⟨A * B * A⁻¹, Lorentz.SL2C.mul_mul_inv_mem_comap_stabilizer B.2⟩
        ⟨rep A u, (rep_apply_mem_momentumSpaceSolutions_iff A).mpr u.2⟩ : Dirac) =
      rep A (littleGroupRep c m p B u) := by
  rw [coe_littleGroupRep_apply, coe_littleGroupRep_apply, map_mul, map_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, rep.inv_self_apply]

/-!

## D. Massless solutions: helicity and chirality

-/

variable {E : ℝ}

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. An element `A` of its little group in `SL(2, ℂ)` acts on a massless solution by phases. It
multiplies the left-handed spinor by the helicity phase of `A`. It multiplies the dual
right-handed spinor by the complex conjugate of this phase. In particular the null rotations act
trivially on massless solutions. -/
lemma coe_littleGroupRep_masslessMomentum_apply (hE : E ≠ 0)
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (masslessMomentum c E 2)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    (littleGroupRep c 0 _ A u : Dirac) =
      ⟨(helicityPhase c hE A : ℂ) • u.1.left, star (helicityPhase c hE A : ℂ) • u.1.dualRight⟩ := by
  obtain ⟨h0, h1⟩ := (mem_momentumSpaceSolutions_masslessMomentum_iff hE).mp u.2
  rw [coe_littleGroupRep_apply, rep_apply_mk,
    LeftHandedWeyl.eq_val_one_smul_basis_one_of_val_zero_eq_zero h0,
    DualRightHandedWeyl.eq_val_zero_smul_basis_zero_of_val_one_eq_zero h1, map_smul, map_smul,
    LeftHandedWeyl.rep_apply_basis_one_eq_helicityPhase_smul hE,
    DualRightHandedWeyl.rep_apply_basis_zero_eq_star_helicityPhase_smul hE,
    smul_comm _ (u.1.left.1 1), smul_comm _ (u.1.dualRight.1 0)]

/-- For a massless Dirac particle, the helicity is half the chirality. Take a particle of nonzero
energy `E` moving along the z axis, with `c` the speed of light. Let `u` be a massless solution
of definite chirality `s`, so that `γ⁵ u = s u` with `s = ±1`. Here `γ⁵` is `gamma5`. Then every
element `A` of the little group multiplies `u` by the helicity representation for `-s`. That
representation has helicity `s / 2`. So left-handed solutions, `s = -1`, have helicity `-1 / 2`,
and right-handed solutions, `s = 1`, have helicity `1 / 2`. -/
lemma coe_littleGroupRep_masslessMomentum_apply_of_gamma5_apply_eq (hE : E ≠ 0) (s : ℤˣ)
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (masslessMomentum c E 2)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2))
    (hu : gamma5 u = ((s : ℤ) : ℂ) • (u : Dirac)) :
    (littleGroupRep c 0 _ A u : Dirac) =
      helicityRepresentation c hE (-(s : ℤ)) A 1 • (u : Dirac) := by
  rw [coe_littleGroupRep_masslessMomentum_apply hE, helicityRepresentation_apply, mul_one,
    Complex.star_def, ← Circle.coe_inv_eq_conj]
  obtain ⟨⟨ψ, χ⟩, hu'⟩ := u
  simp only [gamma5_apply_mk, smul_mk, Dirac.mk.injEq] at hu
  simp only [smul_mk, Dirac.mk.injEq]
  have := HasUniqueDiv.of_isTorsionFree ℂ LeftHandedWeyl
  have := HasUniqueDiv.of_isTorsionFree ℂ DualRightHandedWeyl
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain rfl := neg_eq_self.mp (by simpa using hu.1)
    simp
  · obtain rfl := neg_eq_self.mp (by simpa using hu.2.symm)
    simp

end Dirac

end Fermion
