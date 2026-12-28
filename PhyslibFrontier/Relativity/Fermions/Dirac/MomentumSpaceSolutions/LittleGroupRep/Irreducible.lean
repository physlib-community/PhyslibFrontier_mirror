/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Irreducible
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Equiv
/-!

# Irreducibility of the spin representation of the little group

## i. Overview

A free spin-1/2 particle of mass `m` and four-momentum `p` has its spin states in the solutions of
the Dirac equation in momentum space. The little group of `p` in `SL(2, ℂ)` acts on them by the
spin representation `Fermion.Dirac.littleGroupRep c m p`. Here `c` is the speed of light.

This file shows when the spin representation is irreducible. An irreducible representation has no
subspace other than zero and the whole space that the little group maps to itself. Its states then
form a single multiplet.

At rest and for nonzero mass, the little group is `SU(2)`. A solution at rest is fixed by its
left-handed Weyl spinor, on which `SU(2)` acts irreducibly. So the spin representation at rest is
irreducible. Its two states form one multiplet of spin one-half.

An `SL(2, ℂ)` matrix `A` makes the spin representation at `p` equivalent to that at
`toLorentzGroup A • p`, by `Fermion.Dirac.littleGroupRepEquiv`. So one of them is irreducible
exactly when the other is. Every momentum of the orbit of the rest momentum is reached this way.
So the spin representation is irreducible at every one of them. For positive mass, that orbit is
the whole positive-energy mass shell, so it is irreducible there. A massive Dirac particle then has
spin one-half at every four-momentum, not only at rest.

For a massless particle the spin representation is not irreducible, at any momentum on the
positive-energy massless shell. The little group keeps the chirality of a solution, and both
chiralities occur there. So the left-handed solutions form a subspace kept by the little group that
is neither zero nor everything.

## ii. Key results

- `Fermion.Dirac.isIrreducible_littleGroupRep_restMomentum` : at rest, the spin representation is
  irreducible.
- `Fermion.Dirac.isIrreducible_littleGroupRep_toLorentzGroup_smul_iff` : the spin representations
  at two momenta related by a Lorentz transformation are irreducible together.
- `Fermion.Dirac.isIrreducible_littleGroupRep_of_mem_orbit` : for nonzero mass, the spin
  representation is irreducible at every momentum of the orbit of the rest momentum.
- `Fermion.Dirac.isIrreducible_littleGroupRep_of_mem_massShell` : for positive mass, it is
  irreducible on the positive-energy mass shell.
- `Fermion.Dirac.not_isIrreducible_littleGroupRep_of_mem_massShell_zero` : at every momentum on
  the positive-energy massless shell, the spin representation is not irreducible.

## iii. Table of contents

- A. Spin one-half at rest
- B. Irreducibility on the orbit of the rest momentum
- C. Massless particles

## iv. References

* E. P. Wigner, On unitary representations of the inhomogeneous Lorentz group, Annals of
  Mathematics 40 (1939), section 6, part B, p. 190, where the little group of a reference
  momentum is introduced and its representation fixes that of the Poincaré group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]
* Steane, An introduction to spinors, section VI.A, for the Dirac equation in momentum space and
  its solutions. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector}

/-!

## A. Spin one-half at rest

-/

/-- For nonzero mass, the two spin states at rest form a single multiplet of spin one-half. -/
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

## B. Irreducibility on the orbit of the rest momentum

-/

/-- For a particle of mass `m`, the spin representations at the four-momentum `p` and at its
Lorentz transform `toLorentzGroup A • p` by an `SL(2, ℂ)` matrix `A` are irreducible together. -/
lemma isIrreducible_littleGroupRep_toLorentzGroup_smul_iff (A : SL(2, ℂ)) :
    (littleGroupRep c m (Lorentz.SL2C.toLorentzGroup A • p)).IsIrreducible ↔
      (littleGroupRep c m p).IsIrreducible := by
  rw [← Representation.isIrreducible_comp_iff_of_surjective _
      (f := (Lorentz.SL2C.littleGroupConj A p).toMonoidHom)
      (Lorentz.SL2C.littleGroupConj A p).surjective,
    ← (littleGroupRepEquiv c m A p).isIrreducible_iff]

/-- For a nonzero mass `m`, the spin representation is irreducible at every four-momentum `p` in
the orbit of the rest momentum under the restricted Lorentz group. -/
lemma isIrreducible_littleGroupRep_of_mem_orbit (hm : m ≠ 0)
    (hp : p ∈ MulAction.orbit (LorentzGroup.restricted 3) (restMomentum c m)) :
    (littleGroupRep c m p).IsIrreducible := by
  rw [MulAction.mem_orbit_iff] at hp
  obtain ⟨Λ, rfl⟩ := hp
  obtain ⟨A, rfl⟩ := Lorentz.SL2C.toRestrictedLorentzGroup_surjective Λ
  rw [Subgroup.smul_def, Lorentz.SL2C.coe_toRestrictedLorentzGroup,
    isIrreducible_littleGroupRep_toLorentzGroup_smul_iff]
  exact isIrreducible_littleGroupRep_restMomentum hm

/-- A Dirac particle of positive mass `m` has spin one-half at every four-momentum `p` on its
positive-energy mass shell, as its spin representation is irreducible there. -/
lemma isIrreducible_littleGroupRep_of_mem_massShell (hm : 0 < m) (hp : p ∈ massShell c m) :
    (littleGroupRep c m p).IsIrreducible := by
  rw [massShell_eq_orbit_restMomentum hm] at hp
  exact isIrreducible_littleGroupRep_of_mem_orbit hm.ne' hp

/-!

## C. Massless particles

-/

/-- For a massless particle on the positive-energy massless shell, the little group never mixes the
two chirality states, so its spin representation is not irreducible. -/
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

end Dirac

end Fermion
