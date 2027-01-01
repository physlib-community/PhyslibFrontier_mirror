/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.IsLorentzCovariant.Basic
public import PhyslibFrontier.QFT.MomentumSector.SectorAction
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
/-!

# Lorentz transport between momentum sectors

## i. Overview

A Lorentz-covariant state action maps the sharp states of momentum `p` onto the sharp
states of the transformed momentum. Write `sectorAction p Q` for the operator by which a
symmetry `Q` commuting with translations acts on the sector at `p` (Weinberg's `b(p)`). When
the transformation preserves scattering, it carries `sectorAction p Q` to the operator of the
transformed symmetry at the transformed momentum. For an internal symmetry, one that
commutes with the whole state action, these operators along a Lorentz orbit are therefore
all similar, and have the same characteristic polynomial. For a positive mass, when the group
acts through every proper orthochronous Lorentz transformation, the mass shell is one orbit. An
internal symmetry then has the same eigenvalues on every sector of the shell.

## ii. Key results

- `PairChannel.IsLorentzCovariant.sectorEquiv` : the state action between two sectors.
- `PairChannel.IsLorentzCovariant.sectorAction_conj` : covariance of `sectorAction p Q`.
- `PairChannel.IsLorentzCovariant.sectorAction_of_conj_eq` : similarity of the operators
  `sectorAction p Q` of an internal symmetry along a Lorentz orbit.
- `PairChannel.IsLorentzCovariant.charpoly_sectorAction_conj` : covariance of the
  characteristic polynomial of `sectorAction p Q`.
- `PairChannel.IsLorentzCovariant.charpoly_sectorAction_eq_of_mem_massShell` : an internal
  symmetry has the same characteristic polynomial on every sector of a massive shell.

## iii. Table of contents

- A. Transport between momentum sectors
- B. Symmetries commuting with translations
- C. Internal symmetries on a mass shell

## iv. References

* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the Lorentz transformation of the generators commuting with the momentum
  [ref: mandula2015_scholarpedia].
* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 2](https://doi.org/10.1017/CBO9781139644167.004), §2.5, one-particle states
  [ref: weinberg1995_qft1].
* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {G : Type*} [Group G]
variable {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {Λ : G →* LorentzGroup d} {U : G →* (H ≃ₗ[ℂ] H)}

/-!

## A. Transport between momentum sectors

-/

/-- The state action of a group element, taking the sharp states of momentum `p` onto the
sharp states of the Lorentz-transformed momentum. -/
def IsLorentzCovariant.sectorEquiv (h : IsLorentzCovariant P Λ U) (g : G)
    (p : Lorentz.Vector d) : momentumSector P p ≃ₗ[ℂ] momentumSector P (Λ g • p) :=
  (U g).ofSubmodules _ _ (h.map_momentumSector g p)

variable (h : IsLorentzCovariant P Λ U) {p : Lorentz.Vector d}
include h

@[simp]
lemma IsLorentzCovariant.coe_sectorEquiv_apply (g : G) (v : momentumSector P p) :
    (h.sectorEquiv g p v : H) = U g v := rfl

@[simp]
lemma IsLorentzCovariant.coe_sectorEquiv_symm_apply (g : G)
    (v : momentumSector P (Λ g • p)) : ((h.sectorEquiv g p).symm v : H) = (U g).symm v := rfl

/-!

## B. Symmetries commuting with translations

-/

/-- A Lorentz transformation preserving scattering carries the action of a symmetry commuting
with translations on the sharp states of momentum `p` to the action of the transformed
symmetry on the sharp states of the transformed momentum. -/
lemma IsLorentzCovariant.sectorAction_conj {g : G} (hs : U g ∈ symmetryGroup S)
    (Q : translationCentralizer S P) (p : Lorentz.Vector d) :
    sectorAction (Λ g • p)
        ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
      (h.sectorEquiv g p).conj (sectorAction p Q) := by
  ext v
  simp

/-- The operators by which an internal symmetry acts on the sharp states at two
Lorentz-related momenta are similar under the state action. -/
lemma IsLorentzCovariant.sectorAction_of_conj_eq {Q : translationCentralizer S P} (g : G)
    (hQ : (U g).conj (Q : Module.End ℂ H) = Q) (p : Lorentz.Vector d) :
    sectorAction (Λ g • p) Q = (h.sectorEquiv g p).conj (sectorAction p Q) := by
  ext v
  simpa using (LinearMap.congr_fun hQ v).symm

/-- A Lorentz transformation preserving scattering carries the characteristic polynomial of the
action of a symmetry on a sharp momentum sector to that of the transformed symmetry on the sector
of the transformed momentum. -/
lemma IsLorentzCovariant.charpoly_sectorAction_conj {g : G} (hs : U g ∈ symmetryGroup S)
    (Q : translationCentralizer S P) [Module.Finite ℂ (momentumSector P p)]
    [Module.Finite ℂ (momentumSector P (Λ g • p))] :
    (sectorAction (Λ g • p)
        ⟨(U g).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩).charpoly =
      (sectorAction p Q).charpoly := by
  rw [h.sectorAction_conj hs, LinearEquiv.charpoly_conj]

/-- The actions of an internal symmetry on the sharp states of two Lorentz-related momenta have
the same characteristic polynomial. -/
lemma IsLorentzCovariant.charpoly_sectorAction_smul_of_conj_eq {Q : translationCentralizer S P}
    (g : G) (hQ : (U g).conj (Q : Module.End ℂ H) = Q) [Module.Finite ℂ (momentumSector P p)]
    [Module.Finite ℂ (momentumSector P (Λ g • p))] :
    (sectorAction (Λ g • p) Q).charpoly = (sectorAction p Q).charpoly := by
  rw [h.sectorAction_of_conj_eq g hQ, LinearEquiv.charpoly_conj]

/-!

## C. Internal symmetries on a mass shell

-/

/-- For a positive mass, when the group acts through every proper orthochronous Lorentz
transformation, an internal symmetry has on every sector of the mass shell the characteristic
polynomial it has on the particle at rest. -/
lemma IsLorentzCovariant.charpoly_sectorAction_eq_of_mem_massShell {c : SpeedOfLight} {m : ℝ}
    {Q : translationCentralizer S P} (hΛ : LorentzGroup.restricted d ≤ Λ.range) (hm : 0 < m)
    (hQ : ∀ g, (U g).conj (Q : Module.End ℂ H) = Q) (hp : p ∈ Lorentz.Vector.massShell c m)
    [Module.Finite ℂ (momentumSector P p)]
    [Module.Finite ℂ (momentumSector P (Lorentz.Vector.restMomentum c m))] :
    (sectorAction p Q).charpoly =
      (sectorAction (Lorentz.Vector.restMomentum c m) Q).charpoly := by
  obtain ⟨g, rfl⟩ := Lorentz.Vector.exists_smul_restMomentum_eq_of_restricted_le_range hΛ hm hp
  exact h.charpoly_sectorAction_smul_of_conj_eq g (hQ g)

end PairChannel
