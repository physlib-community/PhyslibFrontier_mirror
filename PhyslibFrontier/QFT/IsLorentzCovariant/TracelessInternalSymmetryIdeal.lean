/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.TranslationCentralizer.InternalSymmetryAlgebra.TracelessInternalSymmetryIdeal
public import PhyslibFrontier.QFT.IsLorentzCovariant.InternalSymmetryAlgebra
/-!

# Internal symmetries with zero trace on the mass shell of a Lorentz-covariant particle

## i. Overview

An internal symmetry `Q` acts on the sharp states of each momentum `p` through
`sectorAction p Q` (Weinberg's `b(p)`). The internal symmetries whose action has zero trace on
every sector of a mass shell form a Lie ideal of the internal symmetry algebra.

Here the group acts covariantly, through every proper orthochronous Lorentz transformation, and
the mass is positive. Then the mass shell is a single Lorentz orbit, and an internal symmetry acts
on each sector of the shell as on the particle at rest, up to a change of basis. So it lies in the
ideal exactly when it has zero trace on the particle at rest. Removing its mean charge at rest
times the identity leaves an internal symmetry in the ideal. The internal symmetry algebra is
therefore the multiples of the identity plus the ideal, and the two overlap only in zero. The
identity commutes with every internal symmetry, so the internal symmetries all commute exactly
when those in the ideal do.

When the sharp states on the shell span the one-particle space, the ideal embeds in the operators
on the states at rest with zero trace commuting with the little group. If the particle at rest has
a single state, the ideal is zero.

## ii. Key results

- `PairChannel.IsLorentzCovariant.mem_tracelessInternalSymmetryIdeal_iff_trace_restMomentum` :
  zero trace at rest is enough for the ideal.
- `PairChannel.IsLorentzCovariant.isCompl_span_internalSymmetryAlgebraOne` : the internal
  symmetry algebra is the multiples of the identity plus the ideal.
- `PairChannel.IsLorentzCovariant.isLieAbelian_internalSymmetryAlgebra_iff` : the internal
  symmetries commute exactly when those in the ideal do.
- `PairChannel.IsLorentzCovariant.finrank_tracelessInternalSymmetryIdeal_add_one` : the ideal has
  one dimension less than the internal symmetry algebra.
- `PairChannel.IsLorentzCovariant.finrank_tracelessInternalSymmetryIdeal_le` : the ideal embeds in
  the operators at rest with zero trace commuting with the little group.
- `PairChannel.IsLorentzCovariant.tracelessInternalSymmetryIdeal_eq_bot` : for a particle with a
  single state at rest, the ideal is zero.

## iii. Table of contents

- A. Zero trace at rest
- B. The identity and the ideal
- C. The ideal at rest
- D. Dimension

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` and its abelian part
  [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum and the Lorentz group
  [ref: mandula2015_scholarpedia].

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
variable {U : G →* (H ≃ₗ[ℂ] H)} {Λ : G →* LorentzGroup d} (h : IsLorentzCovariant P Λ U)
variable {c : SpeedOfLight} {m : ℝ} {Q : internalSymmetryAlgebra S P U}
include h

/-!

## A. Zero trace at rest

-/

/-- For a positive mass, an internal symmetry has zero trace on every sector of the mass shell
exactly when it has zero trace on the particle at rest. -/
lemma IsLorentzCovariant.mem_tracelessInternalSymmetryIdeal_iff_trace_restMomentum
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m) :
    Q ∈ tracelessInternalSymmetryIdeal S P U c m ↔
      LinearMap.trace ℂ _
        (sectorAction (restMomentum c m) (Q : translationCentralizer S P)) = 0 := by
  refine ⟨fun hQ => hQ _ (restMomentum_mem_massShell hm), fun h0 p hp => ?_⟩
  obtain ⟨g, rfl⟩ := exists_smul_restMomentum_eq_of_restricted_le_range hΛ hm hp
  rw [h.sectorAction_of_conj_eq g (mem_internalSymmetryAlgebra_iff.mp Q.2 g),
    LinearMap.trace_conj', h0]

/-- For a positive mass, an internal symmetry has zero trace on every sector of the mass shell
exactly when its mean charge on the particle at rest vanishes. -/
lemma IsLorentzCovariant.mem_tracelessInternalSymmetryIdeal_iff_sectorMeanCharge_restMomentum
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0) :
    Q ∈ tracelessInternalSymmetryIdeal S P U c m ↔
      sectorMeanCharge (restMomentum c m) (Q : translationCentralizer S P) = 0 := by
  rw [h.mem_tracelessInternalSymmetryIdeal_iff_trace_restMomentum hΛ hm,
    trace_sectorAction_eq_zero_iff hr]

/-!

## B. The identity and the ideal

-/

/-- For a positive mass, removing from an internal symmetry its mean charge at rest times the
identity leaves an internal symmetry with zero trace on every sector of the mass shell. -/
lemma IsLorentzCovariant.sub_smul_internalSymmetryAlgebraOne_mem_tracelessInternalSymmetryIdeal
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0)
    (Q : internalSymmetryAlgebra S P U) :
    Q - sectorMeanCharge (restMomentum c m) (Q : translationCentralizer S P) •
      internalSymmetryAlgebraOne ∈ tracelessInternalSymmetryIdeal S P U c m := by
  rw [h.mem_tracelessInternalSymmetryIdeal_iff_sectorMeanCharge_restMomentum hΛ hm hr,
    AddSubgroupClass.coe_sub, SetLike.val_smul, map_sub, map_smul, sectorMeanCharge_one hr,
    smul_eq_mul, mul_one, sub_self]

/-- For a positive mass, every internal symmetry is, in exactly one way, a multiple of the
identity plus an internal symmetry with zero trace on every sector of the mass shell. -/
lemma IsLorentzCovariant.isCompl_span_internalSymmetryAlgebraOne
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0) :
    IsCompl (ℂ ∙ (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U))
      (tracelessInternalSymmetryIdeal S P U c m).toSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_comm, Submodule.disjoint_span_singleton]
    exact fun h1 =>
      absurd h1 (internalSymmetryAlgebraOne_notMem_tracelessInternalSymmetryIdeal hm hr)
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    exact fun Q => ⟨_, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      h.sub_smul_internalSymmetryAlgebraOne_mem_tracelessInternalSymmetryIdeal hΛ hm hr Q,
      add_sub_cancel _ _⟩

/-- For a positive mass, the internal symmetries all commute with each other exactly when those
with zero trace on every sector of the mass shell do. -/
lemma IsLorentzCovariant.isLieAbelian_internalSymmetryAlgebra_iff
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0) :
    IsLieAbelian (internalSymmetryAlgebra S P U) ↔
      IsLieAbelian (tracelessInternalSymmetryIdeal S P U c m) := by
  refine ⟨fun hA => ⟨fun Q R => Subtype.ext (hA.trivial (Q : internalSymmetryAlgebra S P U) R)⟩,
    fun hI => ⟨fun Q R => ?_⟩⟩
  set z := sectorMeanCharge (restMomentum c m) (Q : translationCentralizer S P)
  set w := sectorMeanCharge (restMomentum c m) (R : translationCentralizer S P)
  have hQ := h.sub_smul_internalSymmetryAlgebraOne_mem_tracelessInternalSymmetryIdeal hΛ hm hr Q
  have hR := h.sub_smul_internalSymmetryAlgebraOne_mem_tracelessInternalSymmetryIdeal hΛ hm hr R
  have h0 : ⁅Q - z • internalSymmetryAlgebraOne, R - w • internalSymmetryAlgebraOne⁆ = 0 :=
    congrArg Subtype.val (hI.trivial ⟨_, hQ⟩ ⟨_, hR⟩)
  simpa only [sub_lie, lie_sub, smul_lie, lie_smul, lie_internalSymmetryAlgebraOne_left,
    lie_internalSymmetryAlgebraOne_right, _root_.smul_zero, sub_zero] using h0

/-!

## C. The ideal at rest

-/

/-- For a positive mass, an internal symmetry with zero trace on every sector of the mass shell
acts on the particle at rest with zero trace and commuting with the little group. -/
lemma IsLorentzCovariant.sectorAction_restMomentum_mem_centralizer_inf_ker_trace (hm : 0 < m)
    (hQ : Q ∈ tracelessInternalSymmetryIdeal S P U c m) :
    sectorAction (restMomentum c m) (Q : translationCentralizer S P) ∈
      Subalgebra.toSubmodule (Subalgebra.centralizer ℂ
        (Set.range (h.littleGroupRepresentation (restMomentum c m)))) ⊓
        LinearMap.ker (LinearMap.trace ℂ (momentumSector P (restMomentum c m))) :=
  ⟨h.sectorAction_restMomentum_mem_centralizer Q.2, hQ _ (restMomentum_mem_massShell hm)⟩

/-!

## D. Dimension

-/

section Dimension

variable [Module.Finite ℂ (momentumSector P (restMomentum c m))]

/-- For a massive particle whose sharp states lie on its mass shell, there is exactly one fewer
independent internal symmetry with zero trace on the shell than there are independent internal
symmetries. -/
lemma IsLorentzCovariant.finrank_tracelessInternalSymmetryIdeal_add_one
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) ≠ 0) :
    Module.finrank ℂ (tracelessInternalSymmetryIdeal S P U c m) + 1 =
      Module.finrank ℂ (internalSymmetryAlgebra S P U) := by
  have := h.finite_internalSymmetryAlgebra (S := S) hΛ hm hs
  have h1 : (internalSymmetryAlgebraOne : internalSymmetryAlgebra S P U) ≠ 0 := fun h0 =>
    internalSymmetryAlgebraOne_notMem_tracelessInternalSymmetryIdeal hm hr
      (by rw [h0]; exact zero_mem _)
  rw [← Submodule.finrank_add_eq_of_isCompl (h.isCompl_span_internalSymmetryAlgebraOne hΛ hm hr),
    finrank_span_singleton h1, add_comm]
  rfl

/-- For a massive particle whose sharp states lie on its mass shell, there are at most as many
independent internal symmetries with zero trace on the shell as independent operators on the
states at rest with zero trace commuting with the little group. -/
lemma IsLorentzCovariant.finrank_tracelessInternalSymmetryIdeal_le
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤) :
    Module.finrank ℂ (tracelessInternalSymmetryIdeal S P U c m) ≤
      Module.finrank ℂ ↥(Subalgebra.toSubmodule (Subalgebra.centralizer ℂ
        (Set.range (h.littleGroupRepresentation (restMomentum c m)))) ⊓
        LinearMap.ker (LinearMap.trace ℂ (momentumSector P (restMomentum c m)))) := by
  let f := LinearMap.codRestrict (Subalgebra.toSubmodule (Subalgebra.centralizer ℂ
      (Set.range (h.littleGroupRepresentation (restMomentum c m)))) ⊓
      LinearMap.ker (LinearMap.trace ℂ (momentumSector P (restMomentum c m))))
    ((sectorAction (restMomentum c m)).comp ((internalSymmetryAlgebra S P U).incl.comp
      (tracelessInternalSymmetryIdeal S P U c m).incl) :
        tracelessInternalSymmetryIdeal S P U c m →ₗ[ℂ] _)
    fun Q => h.sectorAction_restMomentum_mem_centralizer_inf_ker_trace hm Q.2
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun Q R he => Subtype.ext ?_
  exact h.injective_sectorAction_restMomentum (S := S) hΛ hm hs (congrArg Subtype.val he)

end Dimension

/-- For a massive particle with a single state at rest whose sharp states lie on its mass shell,
every internal symmetry with zero trace on the shell vanishes. -/
lemma IsLorentzCovariant.tracelessInternalSymmetryIdeal_eq_bot
    (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hs : ⨆ p ∈ massShell c m, momentumSector P p = ⊤)
    (hr : Module.finrank ℂ (momentumSector P (restMomentum c m)) = 1) :
    tracelessInternalSymmetryIdeal S P U c m = ⊥ := by
  have := Module.finite_of_finrank_eq_succ hr
  have := h.finite_internalSymmetryAlgebra (S := S) hΛ hm hs
  have he := h.finrank_tracelessInternalSymmetryIdeal_add_one (S := S) hΛ hm hs (by omega)
  rw [h.finrank_internalSymmetryAlgebra_eq_one hΛ hm hs hr] at he
  rw [← LieSubmodule.toSubmodule_eq_bot, ← Submodule.finrank_eq_zero]
  exact Nat.add_right_cancel he

end PairChannel
