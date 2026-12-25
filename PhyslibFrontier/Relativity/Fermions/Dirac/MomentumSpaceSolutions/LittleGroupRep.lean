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
the one at rest. Lorentz transformations also commute with the chirality `γ⁵`, written `gamma5`.
So, for any mass, the little group keeps the chirality of a solution.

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

So, unlike the massive case at rest, the massless spin representation is not irreducible.
The little group of any massless four-momentum keeps the chirality of a solution. Both
chiralities occur at every such momentum, so the left-handed solutions are a subspace that is
neither zero nor everything. Along the z axis, the only subspaces kept by the little group are
zero, all solutions, and the solutions of one definite chirality. The rotation by `π` about the
direction of motion multiplies the two helicity amplitudes by the different phases `I` and `-I`,
which separates them.

## ii. Key results

- `Fermion.Dirac.littleGroupRep` : the spin representation of the little group of a four-momentum
  on the solutions of the Dirac equation there.
- `Fermion.Dirac.momentumSpaceSolutionsRestMomentumEquiv_littleGroupRep_apply` : at rest, the
  spin representation is the action of `SU(2)` on left-handed Weyl spinors.
- `Fermion.Dirac.isIrreducible_littleGroupRep_restMomentum` : at rest, the spin representation is
  irreducible.
- `Fermion.Dirac.coe_littleGroupRep_mul_mul_inv_apply` : Lorentz transformations relate the spin
  representations at different four-momenta.
- `Fermion.Dirac.gamma5_coe_littleGroupRep_apply_of_gamma5_apply_eq` : for any mass, the little
  group keeps the chirality of a solution.
- `Fermion.Dirac.coe_littleGroupRep_masslessMomentum_apply` : the massless little group acts on
  the massless solutions by the helicity phase and its complex conjugate.
- `Fermion.Dirac.coe_littleGroupRep_masslessMomentum_apply_of_gamma5_apply_eq` : a massless
  solution of chirality `s` has helicity `s / 2`.
- `Fermion.Dirac.not_isIrreducible_littleGroupRep_of_mem_massShell_zero` : for a massless
  particle the spin representation is not irreducible.
- `Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv_symm_fst_mem_and_snd_mem` : along
  the z axis, the rotation by `π` separates the two helicity amplitudes.
- `Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv_symm_one_zero_mem_of_fst_ne_zero` :
  along the z axis, let a subspace kept by the little group contain a solution with a nonzero
  helicity `-1 / 2` amplitude. Then it contains the state of definite helicity `-1 / 2`.
- `Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv_symm_zero_one_mem_of_snd_ne_zero` :
  along the z axis, let a subspace kept by the little group contain a solution with a nonzero
  helicity `1 / 2` amplitude. Then it contains the state of definite helicity `1 / 2`.
- `Fermion.Dirac.eq_bot_or_eq_top_or_exists_forall_mem_iff_gamma5_apply_eq` : along the z axis,
  the only subspaces kept by the little group are zero, all solutions, and the solutions of one
  definite chirality.

## iii. Table of contents

- A. The spin representation
- B. Spin one-half at rest
- C. Lorentz covariance
- D. Massless solutions: helicity and chirality
- E. Massless solutions: the two chirality states are not mixed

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
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. The "little group" of a reference momentum is introduced
  there. Its representation fixes that of the Poincaré group up to equivalence.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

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

/-- The little group keeps the chirality of a solution, for any mass. Let `u` be a solution of the
Dirac equation at the four-momentum `p` with `γ⁵ u = a u`. Here `γ⁵` is the chirality `gamma5` and
`a` is a complex number. Then every element `A` of the little group of `p` sends `u` to a solution
of the same chirality `a`. The reason is that Lorentz transformations commute with `γ⁵`. -/
lemma gamma5_coe_littleGroupRep_apply_of_gamma5_apply_eq
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup) {u : momentumSpaceSolutions c m p} {a : ℂ}
    (hu : gamma5 u = a • (u : Dirac)) :
    gamma5 (littleGroupRep c m p A u : Dirac) = a • (littleGroupRep c m p A u : Dirac) := by
  rw [coe_littleGroupRep_apply, ← mul_apply_eq_comp, ← rep_mul_gamma5_eq_gamma5_mul_rep,
    mul_apply_eq_comp, hu, map_smul]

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

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. In the two helicity amplitudes of `momentumSpaceSolutionsMasslessMomentumEquiv`, an element
`A` of the little group acts diagonally. It multiplies the amplitude of helicity `-1 / 2` by the
helicity phase of `A`, and the amplitude of helicity `1 / 2` by its complex conjugate. -/
lemma momentumSpaceSolutionsMasslessMomentumEquiv_littleGroupRep_apply (hE : E ≠ 0)
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (masslessMomentum c E 2)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    momentumSpaceSolutionsMasslessMomentumEquiv c hE (littleGroupRep c 0 _ A u) =
      ((helicityPhase c hE A : ℂ) * (momentumSpaceSolutionsMasslessMomentumEquiv c hE u).1,
        star (helicityPhase c hE A : ℂ) *
          (momentumSpaceSolutionsMasslessMomentumEquiv c hE u).2) := by
  rw [momentumSpaceSolutionsMasslessMomentumEquiv_apply,
    coe_littleGroupRep_masslessMomentum_apply hE,
    momentumSpaceSolutionsMasslessMomentumEquiv_apply, LeftHandedWeyl.val_smul,
    DualRightHandedWeyl.val_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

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

/-!

## E. Massless solutions: the two chirality states are not mixed

-/

/-- For a massless particle, the spin representation is not irreducible, unlike the massive one at
rest. Take a four-momentum `p` on the positive-energy massless shell, with `c` the speed of light.
The left-handed solutions at `p`, those with `γ⁵ u = -u`, are mapped to themselves by the little
group. Here `γ⁵` is the chirality `gamma5`. They are neither zero nor all solutions, since both
chiralities occur at `p`. Physically, the little group never mixes the two chirality states of a
massless Dirac particle. -/
lemma not_isIrreducible_littleGroupRep_of_mem_massShell_zero (hp : p ∈ massShell c 0) :
    ¬ (littleGroupRep c 0 p).IsIrreducible := by
  intro h
  obtain ⟨v, hv, hv0, hγv⟩ := exists_ne_zero_mem_momentumSpaceSolutions_gamma5_apply_eq hp (-1)
  obtain ⟨w, hw, hw0, hγw⟩ := exists_ne_zero_mem_momentumSpaceSolutions_gamma5_apply_eq hp 1
  let W : Subrepresentation (littleGroupRep c 0 p) :=
    { toSubmodule :=
        (Module.End.eigenspace gamma5 (-1)).comap (momentumSpaceSolutions c 0 p).subtype
      apply_mem_toSubmodule := fun A x hx => by
        rw [Submodule.mem_comap, Submodule.subtype_apply, Module.End.mem_eigenspace_iff] at hx ⊢
        exact gamma5_coe_littleGroupRep_apply_of_gamma5_apply_eq A hx }
  have hW (x : momentumSpaceSolutions c 0 p) : x ∈ W ↔ gamma5 x = (-1 : ℂ) • (x : Dirac) :=
    Module.End.mem_eigenspace_iff
  rcases h.eq_bot_or_eq_top W with h' | h'
  · have hx := (hW ⟨v, hv⟩).mpr (by simpa using hγv)
    rw [h'] at hx
    exact hv0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hx))
  · have hx := (hW ⟨w, hw⟩).mp (h' ▸ Submodule.mem_top)
    have := HasUniqueDiv.of_isTorsionFree ℂ Dirac
    simp only [Units.val_one, Int.cast_one, one_smul] at hγw
    rw [hγw, neg_one_smul] at hx
    exact hw0 (self_eq_neg.mp hx)

/-- The rotation by `π` about the direction of motion separates the two helicity amplitudes.
Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. Let `W` be a subspace of its massless solutions mapped to itself by the little group. Let
the solution with helicity amplitudes `x` lie in `W`. Then the two solutions with only the first
or only the second amplitude of `x` also lie in `W`. The lifted rotation by `π` multiplies the two
amplitudes by `I` and `-I`, with `I` the imaginary unit. Adding and subtracting `I` times the
original solution isolates each amplitude. -/
lemma momentumSpaceSolutionsMasslessMomentumEquiv_symm_fst_mem_and_snd_mem (hE : E ≠ 0)
    (W : Subrepresentation (littleGroupRep c 0 (masslessMomentum c E 2))) {x : ℂ × ℂ}
    (hx : (momentumSpaceSolutionsMasslessMomentumEquiv c hE).symm x ∈ W) :
    (momentumSpaceSolutionsMasslessMomentumEquiv c hE).symm (x.1, 0) ∈ W ∧
      (momentumSpaceSolutionsMasslessMomentumEquiv c hE).symm (0, x.2) ∈ W := by
  set e := momentumSpaceSolutionsMasslessMomentumEquiv c hE
  set A := axialRotation c hE (Circle.exp (Real.pi / 2))
  have hA : (helicityPhase c hE A : ℂ) = I := by
    rw [helicityPhase_axialRotation, Circle.coe_exp, ofReal_div, ofReal_ofNat,
      exp_pi_div_two_mul_I]
  have hrep : littleGroupRep c 0 _ A (e.symm x) = e.symm (I * x.1, -I * x.2) := by
    rw [LinearEquiv.eq_symm_apply,
      momentumSpaceSolutionsMasslessMomentumEquiv_littleGroupRep_apply,
      LinearEquiv.apply_symm_apply, hA, Complex.star_def, conj_I]
  have hAx : e.symm (I * x.1, -I * x.2) ∈ W := hrep ▸ W.apply_mem_toSubmodule A hx
  have h1 : ((x.1, 0) : ℂ × ℂ) = (2 * I)⁻¹ • (I • x + (I * x.1, -I * x.2)) := by
    refine Prod.ext ?_ (by simp)
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    field_simp
    ring
  have h2 : ((0, x.2) : ℂ × ℂ) = (2 * I)⁻¹ • (I • x - (I * x.1, -I * x.2)) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring
  rw [h1, h2, map_smul, map_smul, map_add, map_sub, map_smul]
  exact ⟨W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ hx) hAx),
    W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem (W.toSubmodule.smul_mem _ hx) hAx)⟩

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. Let `W` be a subspace of its massless solutions mapped to itself by the little group. Let
the solution `u` lie in `W`. Suppose its helicity `-1 / 2` amplitude in
`momentumSpaceSolutionsMasslessMomentumEquiv` is nonzero. Then `W` contains the state of definite
helicity `-1 / 2`. This is the solution with amplitudes `(1, 0)`. -/
lemma momentumSpaceSolutionsMasslessMomentumEquiv_symm_one_zero_mem_of_fst_ne_zero (hE : E ≠ 0)
    (W : Subrepresentation (littleGroupRep c 0 (masslessMomentum c E 2)))
    {u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)} (hu : u ∈ W)
    (h : (momentumSpaceSolutionsMasslessMomentumEquiv c hE u).1 ≠ 0) :
    (momentumSpaceSolutionsMasslessMomentumEquiv c hE).symm (1, 0) ∈ W := by
  set e := momentumSpaceSolutionsMasslessMomentumEquiv c hE
  have h' : ((1, 0) : ℂ × ℂ) = (e u).1⁻¹ • ((e u).1, 0) := by simp [h]
  rw [h', map_smul]
  exact W.toSubmodule.smul_mem _
    (momentumSpaceSolutionsMasslessMomentumEquiv_symm_fst_mem_and_snd_mem hE W
      (by rwa [LinearEquiv.symm_apply_apply])).1

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. Let `W` be a subspace of its massless solutions mapped to itself by the little group. Let
the solution `u` lie in `W`. Suppose its helicity `1 / 2` amplitude in
`momentumSpaceSolutionsMasslessMomentumEquiv` is nonzero. Then `W` contains the state of definite
helicity `1 / 2`. This is the solution with amplitudes `(0, 1)`. -/
lemma momentumSpaceSolutionsMasslessMomentumEquiv_symm_zero_one_mem_of_snd_ne_zero (hE : E ≠ 0)
    (W : Subrepresentation (littleGroupRep c 0 (masslessMomentum c E 2)))
    {u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)} (hu : u ∈ W)
    (h : (momentumSpaceSolutionsMasslessMomentumEquiv c hE u).2 ≠ 0) :
    (momentumSpaceSolutionsMasslessMomentumEquiv c hE).symm (0, 1) ∈ W := by
  set e := momentumSpaceSolutionsMasslessMomentumEquiv c hE
  have h' : ((0, 1) : ℂ × ℂ) = (e u).2⁻¹ • (0, (e u).2) := by simp [h]
  rw [h', map_smul]
  exact W.toSubmodule.smul_mem _
    (momentumSpaceSolutionsMasslessMomentumEquiv_symm_fst_mem_and_snd_mem hE W
      (by rwa [LinearEquiv.symm_apply_apply])).2

/-- For a massless particle moving along the z axis, the spin representation splits into the two
chirality states and nothing else. Take a particle of nonzero energy `E`, with four-momentum
`masslessMomentum c E 2` and `c` the speed of light. Let `W` be a subspace of its massless
solutions mapped to itself by the little group. Then `W` is zero, or all solutions, or the
solutions of one definite chirality `s`, those with `γ⁵ u = s u`. Here `γ⁵` is the chirality
`gamma5`. The reason is that the rotation by `π` about the z axis separates the two helicity
amplitudes. -/
lemma eq_bot_or_eq_top_or_exists_forall_mem_iff_gamma5_apply_eq (hE : E ≠ 0)
    (W : Subrepresentation (littleGroupRep c 0 (masslessMomentum c E 2))) :
    W = ⊥ ∨ W = ⊤ ∨ ∃ s : ℤˣ, ∀ u, u ∈ W ↔ gamma5 u = ((s : ℤ) : ℂ) • (u : Dirac) := by
  set e := momentumSpaceSolutionsMasslessMomentumEquiv c hE
  have hmem (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
      u = (e u).1 • e.symm (1, 0) + (e u).2 • e.symm (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add, LinearEquiv.eq_symm_apply]
    simp
  by_cases h10 : e.symm (1, 0) ∈ W <;> by_cases h01 : e.symm (0, 1) ∈ W
  · refine Or.inr (Or.inl (Subrepresentation.toSubmodule_injective
      (Submodule.eq_top_iff'.mpr fun u => ?_)))
    rw [hmem u]
    exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ h10) (W.toSubmodule.smul_mem _ h01)
  · refine Or.inr (Or.inr ⟨-1, fun u => ?_⟩)
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
      gamma5_coe_eq_neg_iff_dualRight_val_zero_eq_zero hE]
    refine ⟨fun hu => by_contra fun h => h01
      (momentumSpaceSolutionsMasslessMomentumEquiv_symm_zero_one_mem_of_snd_ne_zero hE W hu h),
      fun hu => ?_⟩
    rw [hmem u, momentumSpaceSolutionsMasslessMomentumEquiv_apply, hu, zero_smul, add_zero]
    exact W.toSubmodule.smul_mem _ h10
  · refine Or.inr (Or.inr ⟨1, fun u => ?_⟩)
    rw [Units.val_one, Int.cast_one, one_smul, gamma5_coe_eq_self_iff_left_val_one_eq_zero hE]
    refine ⟨fun hu => by_contra fun h => h10
      (momentumSpaceSolutionsMasslessMomentumEquiv_symm_one_zero_mem_of_fst_ne_zero hE W hu h),
      fun hu => ?_⟩
    rw [hmem u, momentumSpaceSolutionsMasslessMomentumEquiv_apply, hu, zero_smul, zero_add]
    exact W.toSubmodule.smul_mem _ h01
  · refine Or.inl (Subrepresentation.toSubmodule_injective
      ((Submodule.eq_bot_iff _).mpr fun u hu => e.injective ?_))
    rw [map_zero]
    exact Prod.ext
      (by_contra fun h => h10
        (momentumSpaceSolutionsMasslessMomentumEquiv_symm_one_zero_mem_of_fst_ne_zero hE W hu h))
      (by_contra fun h => h01
        (momentumSpaceSolutionsMasslessMomentumEquiv_symm_zero_one_mem_of_snd_ne_zero hE W hu h))

end Dirac

end Fermion
