/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer.InternalSymmetryAlgebra.Basic
public import PhyslibFrontier.QFT.IsLorentzCovariant.LittleGroupRepresentation
public import PhyslibFrontier.QFT.IsLorentzCovariant.SectorEquiv
/-!

# Internal symmetries of a Lorentz-covariant particle

## i. Overview

An internal symmetry commutes with the momentum operators and with the state action of every
group element. Here the group acts covariantly, through Lorentz transformations of the momenta.

For a positive mass, suppose that the group acts through every proper orthochronous Lorentz
transformation and that the sharp states on the mass shell span the one-particle space. Then an
internal symmetry is fixed by how it acts on the states of the particle at rest. That action
commutes with the little group, which contains the rotations. So the internal symmetries embed in
the operators on the states at rest that commute with the little group. When the particle at rest
has finitely many states, the internal symmetries form a finite-dimensional Lie algebra. This is
the finiteness of the internal symmetry algebra in the Coleman–Mandula theorem, here for a single
massive multiplet. If the particle at rest has a single state, the only internal symmetries are
the multiples of the identity.

## ii. Key results

- `PairChannel.IsLorentzCovariant.sectorAction_eq_zero_iff_of_mem_massShell` : an internal
  symmetry vanishes on a sector of a massive shell exactly when it vanishes at rest.
- `PairChannel.IsLorentzCovariant.injective_sectorAction_restMomentum` : an internal symmetry is
  fixed by its action on the particle at rest.
- `PairChannel.IsLorentzCovariant.finite_internalSymmetryAlgebra` : the internal symmetries form a
  finite-dimensional Lie algebra.
- `PairChannel.IsLorentzCovariant.finrank_internalSymmetryAlgebra_le_centralizer` : there are at
  most as many independent internal symmetries as operators at rest commuting with the little
  group.
- `PairChannel.IsLorentzCovariant.exists_eq_smul_internalSymmetryAlgebraOne` : for a particle with
  a single state at rest, every internal symmetry is a multiple of the identity.

## iii. Table of contents

- A. Action on the particle at rest
- B. Finite dimension
- C. A single state at rest

## iv. References

* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].
* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the internal symmetry algebra [ref: weinberg2000_qft3].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Lorentz.Vector

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {U : G →* (H ≃ₗ[ℂ] H)} {Q : translationCentralizer S P}
variable {Λ : G →* LorentzGroup d} (h : IsLorentzCovariant P Λ U)
variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector d}
include h

/-!

## A. Action on the particle at rest

-/

/-- For a positive mass, an internal symmetry vanishes on a sector of the mass shell exactly when
it vanishes on the particle at rest. -/
lemma IsLorentzCovariant.sectorAction_eq_zero_iff_of_mem_massShell
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hQ : Q ∈ internalSymmetryAlgebra S P U) (hp : p ∈ massShell c m) :
    sectorAction p Q = 0 ↔ sectorAction (restMomentum c m) Q = 0 := by
  obtain ⟨g, rfl⟩ := exists_smul_restMomentum_eq_of_restricted_le_range hΛ hm hp
  rw [h.sectorAction_of_conj_eq g (hQ g), LinearEquiv.map_eq_zero_iff]

/-- For a massive particle whose sharp states lie on its mass shell, two internal symmetries
acting in the same way on the particle at rest are equal. -/
lemma IsLorentzCovariant.eq_of_sectorAction_restMomentum_eq
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤) {Q R : internalSymmetryAlgebra S P U}
    (he : sectorAction (restMomentum c m) (Q : translationCentralizer S P) =
      sectorAction (restMomentum c m) (R : translationCentralizer S P)) : Q = R := by
  have hD : ((Q - R : internalSymmetryAlgebra S P U) : translationCentralizer S P) ∈
      internalSymmetryAlgebra S P U := (Q - R).2
  have h0 : sectorAction (restMomentum c m)
      ((Q - R : internalSymmetryAlgebra S P U) : translationCentralizer S P) = 0 := by
    rw [AddSubgroupClass.coe_sub, map_sub, he, sub_self]
  have hk : LinearMap.ker (((Q - R : internalSymmetryAlgebra S P U) :
      translationCentralizer S P) : Module.End ℂ H) = ⊤ := by
    refine eq_top_iff.mpr (hs ▸ iSup₂_le fun p hp v hv => ?_)
    have hz := (h.sectorAction_eq_zero_iff_of_mem_massShell hΛ hm hD hp).mpr h0
    simpa using congrArg (fun f => (f ⟨v, hv⟩ : H)) hz
  have hz := LinearMap.ker_eq_top.mp hk
  simp only [AddSubgroupClass.coe_sub] at hz
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hz))

/-- For a massive particle whose sharp states lie on its mass shell, an internal symmetry is fixed
by its action on the particle at rest. -/
lemma IsLorentzCovariant.injective_sectorAction_restMomentum
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤) :
    Function.Injective
      ((sectorAction (restMomentum c m)).comp (internalSymmetryAlgebra S P U).incl) :=
  fun _ _ he => h.eq_of_sectorAction_restMomentum_eq hΛ hm hs he

/-- The action of an internal symmetry on the particle at rest commutes with every operator by
which the little group acts on the states at rest. -/
lemma IsLorentzCovariant.sectorAction_restMomentum_mem_centralizer
    (hQ : Q ∈ internalSymmetryAlgebra S P U) :
    sectorAction (restMomentum c m) Q ∈
      Subalgebra.centralizer ℂ (Set.range (h.littleGroupRepresentation (restMomentum c m))) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨g, rfl⟩
  exact (h.commute_littleGroupRepresentation hQ g).eq.symm

/-!

## B. Finite dimension

-/

variable [Module.Finite ℂ (momentumSector P (restMomentum c m))]

/-- For a massive particle whose sharp states lie on its mass shell, the internal symmetries form
a finite-dimensional Lie algebra. -/
lemma IsLorentzCovariant.finite_internalSymmetryAlgebra
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤) :
    Module.Finite ℂ (internalSymmetryAlgebra S P U) :=
  Module.Finite.of_injective _ (h.injective_sectorAction_restMomentum (S := S) hΛ hm hs)

/-- For a massive particle whose sharp states lie on its mass shell, the number of independent
internal symmetries is at most the square of the number of states at rest. -/
lemma IsLorentzCovariant.finrank_internalSymmetryAlgebra_le
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤) :
    Module.finrank ℂ (internalSymmetryAlgebra S P U) ≤
      Module.finrank ℂ (momentumSector P (restMomentum c m)) ^ 2 := by
  have hf := LinearMap.finrank_le_finrank_of_injective
    (h.injective_sectorAction_restMomentum (S := S) hΛ hm hs)
  rwa [Module.finrank_linearMap, ← sq] at hf

/-- For a massive particle whose sharp states lie on its mass shell, there are at most as many
independent internal symmetries as independent operators on the states at rest commuting with
the little group. -/
lemma IsLorentzCovariant.finrank_internalSymmetryAlgebra_le_centralizer
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤) :
    Module.finrank ℂ (internalSymmetryAlgebra S P U) ≤
      Module.finrank ℂ (Subalgebra.centralizer ℂ
        (Set.range (h.littleGroupRepresentation (restMomentum c m)))) := by
  let f := (((sectorAction (restMomentum c m)).comp
    (internalSymmetryAlgebra S P U).incl : internalSymmetryAlgebra S P U →ₗ[ℂ] _).codRestrict
    (Subalgebra.toSubmodule (Subalgebra.centralizer ℂ
      (Set.range (h.littleGroupRepresentation (restMomentum c m))))))
    fun Q => h.sectorAction_restMomentum_mem_centralizer Q.2
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun Q R he => ?_
  exact h.injective_sectorAction_restMomentum (S := S) hΛ hm hs (congrArg Subtype.val he)

/-!

## C. A single state at rest

-/

omit [Module.Finite ℂ (momentumSector P (restMomentum c m))] in
/-- For a massive particle with a single state at rest whose sharp states lie on its mass shell,
there is exactly one independent internal symmetry. -/
lemma IsLorentzCovariant.finrank_internalSymmetryAlgebra_eq_one
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) = 1) :
    Module.finrank ℂ (internalSymmetryAlgebra S P U) = 1 := by
  have := Module.finite_of_finrank_eq_succ hr
  have := h.finite_internalSymmetryAlgebra (S := S) hΛ hm hs
  have := Module.nontrivial_of_finrank_eq_succ hr
  have : Nontrivial H := Subtype.val_injective.nontrivial
    (α := momentumSector P (restMomentum c m))
  refine le_antisymm ?_ (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨_, internalSymmetryAlgebraOne_ne_zero⟩)
  simpa [hr] using h.finrank_internalSymmetryAlgebra_le (S := S) hΛ hm hs

omit [Module.Finite ℂ (momentumSector P (restMomentum c m))] in
/-- For a massive particle with a single state at rest whose sharp states lie on its mass shell,
every internal symmetry is a multiple of the identity. -/
lemma IsLorentzCovariant.exists_eq_smul_internalSymmetryAlgebraOne
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) = 1)
    (Q : internalSymmetryAlgebra S P U) :
    ∃ z : ℂ, Q = z • internalSymmetryAlgebraOne := by
  have := Module.nontrivial_of_finrank_eq_succ hr
  have : Nontrivial H := Subtype.val_injective.nontrivial
    (α := momentumSector P (restMomentum c m))
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' _ internalSymmetryAlgebraOne_ne_zero).mp
    (h.finrank_internalSymmetryAlgebra_eq_one hΛ hm hs hr) Q
  exact ⟨z, hz.symm⟩

end PairChannel
