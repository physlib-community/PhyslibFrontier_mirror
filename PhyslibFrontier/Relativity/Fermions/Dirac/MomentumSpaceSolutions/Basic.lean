/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.ChargeConjugation
public import PhyslibFrontier.Relativity.Fermions.Dirac.GammaMatrices
public import PhyslibFrontier.Relativity.Fermions.Weyl.DualRightHanded
public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# Momentum-space solutions of the Dirac equation

## i. Overview

A free spin-1/2 particle of mass `m` and four-momentum `p` is described by a plane wave whose
Dirac spinor `u` solves the Dirac equation in momentum space, `p̸ u = m c u`, with `c` the speed
of light. Here the slash `p̸` is Physlib's `Fermion.Dirac.gammaMatrix p`, and the time component
of `p` is the energy divided by `c`. These spinors are the `u(p)` of Peskin and Schroeder,
section 3.3. They form the complex vector space `Fermion.Dirac.momentumSpaceSolutions c m p`.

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

Taking a negative mass parameter `-m` gives the equation `p̸ v = -m c v` of the spinors `v(p)` of
Peskin and Schroeder, section 3.3. These describe antiparticles. The chirality `γ⁵`, which is
Physlib's `Fermion.Dirac.gamma5`, anticommutes with the slash. So it maps the solutions for the
mass `m` onto those for the mass `-m`. Charge conjugation, `Fermion.Dirac.chargeConjugation`, is
antilinear and anticommutes with the slash too. So it also maps the solutions for the mass `m`
onto those for the mass `-m`. Reversing the four-momentum has the same effect as reversing the sign
of the mass, since the slash is linear in the four-momentum.

For a massless particle the equation is `p̸ u = 0`. The slash exchanges the left-handed and dual
right-handed components, so the equation splits into one Weyl equation for each component.
Taking `m = 0` above, the chirality `γ⁵` maps massless solutions to massless solutions. For a
particle moving along the z axis, with four-momentum `masslessMomentum c E 2` of energy `E`, a
solution has zero spin-up left-handed component and zero
spin-down right-handed component. It is fixed by the two remaining components, by
`Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv`. So the solutions there have dimension
two: one state is left-handed and one right-handed. Every momentum on the positive-energy massless
shell is a Lorentz transform of this one. Lorentz transformations keep the dimension of the
solution space, so the massless solutions have dimension two on the whole shell. They also keep
the chirality, so nonzero left-handed and right-handed solutions exist on the whole shell.

The Dirac equation is also invariant under parity, `LorentzGroup.parity`, which reverses the
spatial momentum. On Dirac spinors parity acts by the time gamma matrix `γ⁰`, which is
`Fermion.Dirac.gamma (Sum.inl 0)`. It maps the solutions at `p` onto those at the
parity-reflected four-momentum, for every mass.

## ii. Key results

- `Fermion.Dirac.momentumSpaceSolutions` : the solutions of the Dirac equation in momentum space.
- `Fermion.Dirac.minkowskiProduct_self_eq_of_mem_momentumSpaceSolutions` : a nonzero solution only
  exists on the mass shell.
- `Fermion.Dirac.map_rep_momentumSpaceSolutions` : Lorentz covariance of the solutions.
- `Fermion.Dirac.finrank_momentumSpaceSolutions_toLorentzGroup_smul` : Lorentz transformations keep
  the number of spin states.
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
- `Fermion.Dirac.gamma5_apply_mem_momentumSpaceSolutions_neg_iff` : the chirality maps the
  solutions for the mass `m` to the solutions for the mass `-m`.
- `Fermion.Dirac.chargeConjugation_mem_momentumSpaceSolutions_neg_iff` : charge conjugation maps
  the solutions for the mass `m` to the solutions for the mass `-m`.
- `Fermion.Dirac.momentumSpaceSolutions_neg` : the solutions at the reversed four-momentum are
  those for the opposite sign of the mass.
- `Fermion.Dirac.mk_mem_momentumSpaceSolutions_zero_iff` : the massless Dirac equation splits into
  two Weyl equations.
- `Fermion.Dirac.gamma5_apply_mem_momentumSpaceSolutions_zero` : the chirality maps massless
  solutions to massless solutions.
- `Fermion.Dirac.mem_momentumSpaceSolutions_masslessMomentum_iff` : the massless solutions for a
  particle moving along the z axis.
- `Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv` : such a solution is fixed by its
  left-handed spin-down and right-handed spin-up components.
- `Fermion.Dirac.gamma5_coe_eq_neg_iff_dualRight_val_zero_eq_zero` : such a solution is
  left-handed exactly when its amplitude of helicity `1 / 2` is zero.
- `Fermion.Dirac.gamma5_coe_eq_self_iff_left_val_one_eq_zero` : such a solution is right-handed
  exactly when its amplitude of helicity `-1 / 2` is zero.
- `Fermion.Dirac.finrank_momentumSpaceSolutions_of_mem_massShell_zero` : on the positive-energy
  massless shell the solutions form a space of dimension two.
- `Fermion.Dirac.exists_ne_zero_mem_momentumSpaceSolutions_gamma5_apply_eq` : both chiralities
  occur at every massless four-momentum.
- `Fermion.Dirac.gamma_inl_zero_apply_mem_momentumSpaceSolutions_parity_smul_iff` :
  parity maps the solutions at a four-momentum onto those at the parity-reflected four-momentum.

## iii. Table of contents

- A. The solutions in momentum space
- B. The mass shell condition
- C. Lorentz covariance
- D. Solutions at rest
- E. Two spin states
- F. Chirality, charge conjugation and the sign of the mass
- G. Massless solutions and chirality
- H. Parity

## iv. References

* Steane, An introduction to spinors, section VI.A, for the Dirac equation in momentum space and
  the condition on the Weyl components at rest.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, for the spinors
  `u(p)` and `v(p)`, and section 3.6, for parity acting on Dirac spinors by `γ⁰`.
  [ref: peskin_schroeder_qft]
* Wikipedia, Weyl equation, introduction, for a Dirac fermion as two Weyl fermions of opposite
  chirality coupled only by the mass term, so that they decouple for a massless particle.
  <https://en.wikipedia.org/wiki/Weyl_equation>. [ref: wikipedia_weyl_equation]
* Wikipedia, Gamma matrices, section Weyl (chiral) basis, for the block form of the gamma
  matrices and of `γ⁵` used to split the massless equation.
  <https://en.wikipedia.org/wiki/Gamma_matrices#Weyl_(chiral)_basis>.
  [ref: wikipedia_gamma_matrices]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for charge
  conjugation mapping the spinors `u(p)` to the spinors `v(p)`. [ref: peskin_schroeder_qft]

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

/-- Lorentz transformations keep the number of spin states. The solutions at the transformed
momentum `toLorentzGroup A • p` have the same dimension as those at the four-momentum `p`, for an
`SL(2, ℂ)` matrix `A`. The map `rep A` sends the second space onto the first. -/
lemma finrank_momentumSpaceSolutions_toLorentzGroup_smul (A : SL(2, ℂ)) :
    Module.finrank ℂ (momentumSpaceSolutions c m (Lorentz.SL2C.toLorentzGroup A • p)) =
      Module.finrank ℂ (momentumSpaceSolutions c m p) := by
  rw [← map_rep_momentumSpaceSolutions,
    ← (Submodule.equivMapOfInjective _ (rep.apply_bijective A).injective _).finrank_eq]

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
  simpa only [Lorentz.SL2C.toLorentzGroup_smul_eq_of_mem_comap_stabilizer hA] using
    (rep_apply_mem_momentumSpaceSolutions_iff A).mpr hu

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
    finrank_momentumSpaceSolutions_toLorentzGroup_smul,
    finrank_momentumSpaceSolutions_restMomentum hm.ne']

/-!

## F. Chirality, charge conjugation and the sign of the mass

-/

/-- The chirality `γ⁵`, which is `gamma5`, turns solutions for the mass `m` into solutions for the
mass `-m`. A Dirac spinor `u` solves `p̸ u = m c u` at the four-momentum `p` exactly when `γ⁵ u`
solves `p̸ (γ⁵ u) = -m c γ⁵ u`. Here `c` is the speed of light. The reason is that `γ⁵`
anticommutes with the slash `p̸` (Physlib's `gamma5_mul_gammaMatrix`). So `γ⁵` maps the spinors
`u(p)` to the spinors `v(p)`. -/
lemma gamma5_apply_mem_momentumSpaceSolutions_neg_iff :
    gamma5 u ∈ momentumSpaceSolutions c (-m) p ↔ u ∈ momentumSpaceSolutions c m p := by
  have hinj : Function.Injective gamma5 :=
    Function.LeftInverse.injective (g := gamma5) gamma5_gamma5_apply
  rw [mem_momentumSpaceSolutions_iff, mem_momentumSpaceSolutions_iff, ← mul_apply_eq_comp,
    ← neg_neg (gammaMatrix p * gamma5), ← gamma5_mul_gammaMatrix, LinearMap.neg_apply,
    mul_apply_eq_comp, neg_mul, Complex.ofReal_neg, _root_.neg_smul, neg_inj, ← map_smul,
    hinj.eq_iff]

/-- Charge conjugation maps the solutions of the Dirac equation for the mass `m` onto those for
the mass `-m`. -/
lemma chargeConjugation_mem_momentumSpaceSolutions_neg_iff :
    chargeConjugation u ∈ momentumSpaceSolutions c (-m) p ↔ u ∈ momentumSpaceSolutions c m p := by
  rw [mem_momentumSpaceSolutions_iff, mem_momentumSpaceSolutions_iff,
    ← (Function.LeftInverse.injective chargeConjugation_chargeConjugation).eq_iff
      (a := gammaMatrix p u),
    chargeConjugation_gammaMatrix_apply, map_smulₛₗ, Complex.conj_ofReal, neg_eq_iff_eq_neg,
    neg_mul, Complex.ofReal_neg, _root_.neg_smul]

/-- The solutions of the Dirac equation for the mass `m` at the reversed four-momentum `-p` are
the solutions for the mass `-m` at `p`. -/
lemma momentumSpaceSolutions_neg (c : SpeedOfLight) (m : ℝ) (p : Lorentz.Vector) :
    momentumSpaceSolutions c m (-p) = momentumSpaceSolutions c (-m) p := by
  ext u
  rw [mem_momentumSpaceSolutions_iff, mem_momentumSpaceSolutions_iff, map_neg,
    LinearMap.neg_apply, neg_eq_iff_eq_neg, neg_mul, Complex.ofReal_neg, _root_.neg_smul]

/-!

## G. Massless solutions and chirality

-/

/-- For a massless particle, the Dirac equation in momentum space splits into two Weyl equations.
A Dirac spinor solves it at the four-momentum `p` exactly when its left-handed part and its dual
right-handed part each solve it on their own. The slash of `p` exchanges the two parts, so each
part must be sent to zero separately. -/
lemma mk_mem_momentumSpaceSolutions_zero_iff (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    ⟨ψ, χ⟩ ∈ momentumSpaceSolutions c 0 p ↔
      ⟨ψ, 0⟩ ∈ momentumSpaceSolutions c 0 p ∧ ⟨0, χ⟩ ∈ momentumSpaceSolutions c 0 p := by
  simp only [mem_momentumSpaceSolutions_iff, zero_mul, Complex.ofReal_zero, zero_smul,
    gammaMatrix_apply_mk, mk_eq_zero_iff, LeftHandedWeyl.mk_eq_zero_iff,
    DualRightHandedWeyl.mk_eq_zero_iff, LeftHandedWeyl.val_zero, DualRightHandedWeyl.val_zero,
    Matrix.mulVec_zero, true_and, and_true]
  exact and_comm

/-- For a massless particle, the chirality `γ⁵`, which is `gamma5`, maps the solutions of the
Dirac equation at the four-momentum `p` to solutions. This is the case of zero mass of
`gamma5_apply_mem_momentumSpaceSolutions_neg_iff`, since then the masses `m` and `-m` agree. So
the massless solutions split into left-handed and right-handed ones. -/
lemma gamma5_apply_mem_momentumSpaceSolutions_zero (hu : u ∈ momentumSpaceSolutions c 0 p) :
    gamma5 u ∈ momentumSpaceSolutions c 0 p := by
  simpa only [neg_zero] using gamma5_apply_mem_momentumSpaceSolutions_neg_iff.mpr hu

variable {E : ℝ}

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. A Dirac spinor solves the massless Dirac equation at its four-momentum
`masslessMomentum c E 2` exactly when two components vanish. These are the spin-up component of
its left-handed spinor and the spin-down component of its dual right-handed spinor. -/
lemma mem_momentumSpaceSolutions_masslessMomentum_iff (hE : E ≠ 0) :
    u ∈ momentumSpaceSolutions c 0 (masslessMomentum c E 2) ↔
      u.left.val 0 = 0 ∧ u.dualRight.val 1 = 0 := by
  obtain ⟨ψ, χ⟩ := u
  have hEc : (E : ℂ) / c.val ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hE) (Complex.ofReal_ne_zero.mpr c.pos.ne')
  rw [mem_momentumSpaceSolutions_iff, zero_mul, Complex.ofReal_zero, zero_smul,
    gammaMatrix_apply_mk, mk_eq_zero_iff, LeftHandedWeyl.mk_eq_zero_iff,
    DualRightHandedWeyl.mk_eq_zero_iff, and_comm]
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, masslessMomentum_apply_inr,
    PauliMatrix.pauliMatrix_inl_zero_eq_one, PauliMatrix.pauliMatrix_inr_two,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, funext_iff, Fin.forall_fin_two,
    Matrix.mulVec, dotProduct, ← Complex.coe_smul, hEc]

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. A massless solution at its four-momentum is fixed by two complex amplitudes. The first is
the spin-down component of its left-handed spinor, the state of helicity `-1 / 2`. The second is
the spin-up component of its dual right-handed spinor, the state of helicity `1 / 2`. A pair of
amplitudes is sent back to the solution with these components along `basis 1` and `basis 0`. -/
noncomputable def momentumSpaceSolutionsMasslessMomentumEquiv (c : SpeedOfLight) (hE : E ≠ 0) :
    momentumSpaceSolutions c 0 (masslessMomentum c E 2) ≃ₗ[ℂ] ℂ × ℂ where
  toFun u := (u.1.left.val 1, u.1.dualRight.val 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨⟨a.1 • LeftHandedWeyl.basis 1, a.2 • DualRightHandedWeyl.basis 0⟩,
    (mem_momentumSpaceSolutions_masslessMomentum_iff hE).mpr
      ⟨by simp [LeftHandedWeyl.basis_val], by simp [DualRightHandedWeyl.basis_val]⟩⟩
  left_inv u := by
    obtain ⟨⟨ψ, χ⟩, hu⟩ := u
    obtain ⟨h0, h1⟩ := (mem_momentumSpaceSolutions_masslessMomentum_iff hE).mp hu
    refine Subtype.ext ?_
    simp only [Dirac.mk.injEq]
    exact ⟨(LeftHandedWeyl.eq_val_one_smul_basis_one_of_val_zero_eq_zero h0).symm,
      (DualRightHandedWeyl.eq_val_zero_smul_basis_zero_of_val_one_eq_zero h1).symm⟩
  right_inv a := by simp [LeftHandedWeyl.basis_val, DualRightHandedWeyl.basis_val]

/-- The two amplitudes of a massless solution along the z axis are the spin-down component of its
left-handed spinor and the spin-up component of its dual right-handed spinor. -/
@[simp]
lemma momentumSpaceSolutionsMasslessMomentumEquiv_apply (hE : E ≠ 0)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    momentumSpaceSolutionsMasslessMomentumEquiv c hE u = (u.1.left.val 1, u.1.dualRight.val 0) :=
  rfl

/-- The massless solution along the z axis with amplitudes `a` has the left-handed spinor
`a.1 • basis 1` and the dual right-handed spinor `a.2 • basis 0`. -/
@[simp]
lemma coe_momentumSpaceSolutionsMasslessMomentumEquiv_symm_apply (hE : E ≠ 0) (a : ℂ × ℂ) :
    ((momentumSpaceSolutionsMasslessMomentumEquiv c hE).symm a : Dirac) =
      ⟨a.1 • LeftHandedWeyl.basis 1, a.2 • DualRightHandedWeyl.basis 0⟩ := rfl

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. A massless solution `u` at its four-momentum is left-handed, `γ⁵ u = -u`, exactly when its
amplitude of helicity `1 / 2` is zero. This is the spin-up component of its dual right-handed
spinor. Here `γ⁵` is the chirality `gamma5`. -/
lemma gamma5_coe_eq_neg_iff_dualRight_val_zero_eq_zero (hE : E ≠ 0)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    gamma5 u = -(u : Dirac) ↔ u.1.dualRight.val 0 = 0 := by
  have h1 := ((mem_momentumSpaceSolutions_masslessMomentum_iff hE).mp u.2).2
  rw [gamma5_apply_eq_neg_iff]
  exact ⟨fun h => by rw [h, DualRightHandedWeyl.val_zero, Pi.zero_apply],
    fun h => DualRightHandedWeyl.eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero h h1⟩

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. A massless solution `u` at its four-momentum is right-handed, `γ⁵ u = u`, exactly when its
amplitude of helicity `-1 / 2` is zero. This is the spin-down component of its left-handed spinor.
Here `γ⁵` is the chirality `gamma5`. -/
lemma gamma5_coe_eq_self_iff_left_val_one_eq_zero (hE : E ≠ 0)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    gamma5 u = (u : Dirac) ↔ u.1.left.val 1 = 0 := by
  have h0 := ((mem_momentumSpaceSolutions_masslessMomentum_iff hE).mp u.2).1
  rw [gamma5_apply_eq_self_iff]
  exact ⟨fun h => by rw [h, LeftHandedWeyl.val_zero, Pi.zero_apply],
    fun h => LeftHandedWeyl.eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero h0 h⟩

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. The solutions of the massless Dirac equation at its four-momentum form a space of
dimension two, one dimension for each helicity. -/
lemma finrank_momentumSpaceSolutions_masslessMomentum (hE : E ≠ 0) :
    Module.finrank ℂ (momentumSpaceSolutions c 0 (masslessMomentum c E 2)) = 2 := by
  rw [(momentumSpaceSolutionsMasslessMomentumEquiv c hE).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- The solutions of the massless Dirac equation at every four-momentum `p` on the positive-energy
massless shell form a space of dimension two. The momentum `p` is a Lorentz transform of a
momentum along the z axis, and the transformation maps the solutions there onto those at `p`. -/
lemma finrank_momentumSpaceSolutions_of_mem_massShell_zero (hp : p ∈ massShell c 0) :
    Module.finrank ℂ (momentumSpaceSolutions c 0 p) = 2 := by
  obtain ⟨A, rfl⟩ := exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  rw [finrank_momentumSpaceSolutions_toLorentzGroup_smul,
    finrank_momentumSpaceSolutions_masslessMomentum one_ne_zero]

/-- Both chiralities occur at every massless four-momentum. Take a four-momentum `p` on the
positive-energy massless shell, with `c` the speed of light. Take a sign `s`, equal to `1` or
`-1`. Then there is a nonzero massless solution `u` at `p` with `γ⁵ u = s u`. Here `γ⁵` is the
chirality `gamma5`. Along the z axis, the solution with only one of the two helicity amplitudes
has definite chirality. A Lorentz transformation carries it to `p` and keeps its chirality. -/
lemma exists_ne_zero_mem_momentumSpaceSolutions_gamma5_apply_eq (hp : p ∈ massShell c 0)
    (s : ℤˣ) : ∃ u ∈ momentumSpaceSolutions c 0 p, u ≠ 0 ∧ gamma5 u = ((s : ℤ) : ℂ) • u := by
  obtain ⟨A, rfl⟩ := exists_toLorentzGroup_smul_masslessMomentum_eq one_pos hp
  obtain ⟨u, hu, hu0, hs⟩ : ∃ u ∈ momentumSpaceSolutions c 0 (masslessMomentum c 1 2),
      u ≠ 0 ∧ gamma5 u = ((s : ℤ) : ℂ) • u := by
    set e := momentumSpaceSolutionsMasslessMomentumEquiv c one_ne_zero
    rcases Int.units_eq_one_or s with rfl | rfl
    · refine ⟨e.symm (0, 1), (e.symm (0, 1)).2, ?_, ?_⟩
      · simp [e, DualRightHandedWeyl.basis.ne_zero]
      · rw [Units.val_one, Int.cast_one, one_smul,
          gamma5_coe_eq_self_iff_left_val_one_eq_zero one_ne_zero]
        exact congrArg Prod.fst (e.apply_symm_apply (0, 1))
    · refine ⟨e.symm (1, 0), (e.symm (1, 0)).2, ?_, ?_⟩
      · simp [e, LeftHandedWeyl.basis.ne_zero]
      · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
          gamma5_coe_eq_neg_iff_dualRight_val_zero_eq_zero one_ne_zero]
        exact congrArg Prod.snd (e.apply_symm_apply (1, 0))
  refine ⟨rep A u, (rep_apply_mem_momentumSpaceSolutions_iff A).mpr hu,
    fun h => hu0 ((map_eq_zero_iff _ (rep.apply_bijective A).injective).mp h), ?_⟩
  rw [← mul_apply_eq_comp, ← rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp, hs, map_smul]

/-!

## H. Parity

-/

/-- The Dirac equation is invariant under parity. The spinor `γ⁰ u` solves it at the
parity-reflected four-momentum exactly when the spinor `u` solves it at the four-momentum `p`.
Here `γ⁰` is the time gamma matrix `gamma (Sum.inl 0)`, by which parity acts on Dirac spinors. -/
lemma gamma_inl_zero_apply_mem_momentumSpaceSolutions_parity_smul_iff :
    gamma (Sum.inl 0) u ∈ momentumSpaceSolutions c m ((LorentzGroup.parity : LorentzGroup 3) • p) ↔
      u ∈ momentumSpaceSolutions c m p := by
  rw [mem_momentumSpaceSolutions_iff, mem_momentumSpaceSolutions_iff,
    gammaMatrix_parity_smul_gamma_inl_zero_apply, ← map_smul]
  exact (Function.LeftInverse.injective gamma_inl_zero_gamma_inl_zero_apply).eq_iff

end Dirac

end Fermion
