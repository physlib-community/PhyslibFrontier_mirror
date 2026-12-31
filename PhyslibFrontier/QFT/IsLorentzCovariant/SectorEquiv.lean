/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.IsLorentzCovariant.Basic
public import PhyslibFrontier.QFT.MomentumSector.SectorAction
/-!

# Lorentz transport between momentum sectors

## i. Overview

A Lorentz-covariant state action maps the sharp states of momentum `p` onto the sharp
states of the transformed momentum. Write `sectorAction p Q` for the operator by which a
symmetry `Q` commuting with translations acts on the sector at `p` (Weinberg's `b(p)`). When
the transformation preserves scattering, it carries `sectorAction p Q` to the operator of the
transformed symmetry at the transformed momentum. For an internal symmetry, one that
commutes with the whole state action, these operators along a Lorentz orbit are therefore
all similar.

## ii. Key results

- `PairChannel.IsLorentzCovariant.sectorEquiv` : the state action between two sectors.
- `PairChannel.IsLorentzCovariant.sectorAction_conj` : covariance of `sectorAction p Q`.
- `PairChannel.IsLorentzCovariant.sectorAction_of_conj_eq` : similarity of the operators
  `sectorAction p Q` of an internal symmetry along a Lorentz orbit.

## iii. Table of contents

- A. Transport between momentum sectors
- B. Symmetries commuting with translations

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

end PairChannel
