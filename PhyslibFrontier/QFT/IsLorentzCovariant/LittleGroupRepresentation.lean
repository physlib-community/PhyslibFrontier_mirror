/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.IsLorentzCovariant.SectorEquiv
/-!

# Little group action on a momentum sector

## i. Overview

The elements of the group whose Lorentz transformations fix a momentum `p` form its little
group. This group acts linearly on the sharp states of momentum `p`, for instance on the
spin states of a massive particle at rest. A little group element preserving scattering acts
by conjugation on `sectorAction p Q`, the operator by which a symmetry `Q` commuting with
translations acts on this sector (Weinberg's `b(p)`). For an internal symmetry, one that
commutes with the whole state action, this operator commutes with the little group action.

## ii. Key results

- `PairChannel.IsLorentzCovariant.littleGroupRepresentation` : the little group action on
  a sector.
- `PairChannel.IsLorentzCovariant.sectorAction_conj_of_mem_comap_stabilizer` : the little
  group acts on `sectorAction p Q` by conjugation.
- `PairChannel.IsLorentzCovariant.commute_littleGroupRepresentation` : internal symmetries
  commute with the little group.

## iii. Table of contents

- A. The little group representation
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
variable (h : IsLorentzCovariant P Λ U) {p : Lorentz.Vector d}
include h

/-!

## A. The little group representation

-/

/-- The action on the sharp states of momentum `p` of the group elements whose Lorentz
transformations fix `p`. -/
def IsLorentzCovariant.littleGroupRepresentation (p : Lorentz.Vector d) :
    Representation ℂ ((MulAction.stabilizer (LorentzGroup d) p).comap Λ)
      (momentumSector P p) where
  toFun g := ((U g.1 : H ≃ₗ[ℂ] H) : Module.End ℂ H).restrict
    fun _ hv => h.mem_momentumSector_of_mem_comap_stabilizer g.2 hv
  map_one' := by
    ext v
    simp
  map_mul' g g' := by
    ext v
    simp

@[simp]
lemma IsLorentzCovariant.coe_littleGroupRepresentation_apply
    (g : (MulAction.stabilizer (LorentzGroup d) p).comap Λ) (v : momentumSector P p) :
    (h.littleGroupRepresentation p g v : H) = U g.1 v := rfl

/-!

## B. Symmetries commuting with translations

-/

/-- A little group element preserving scattering acts by conjugation on the operator by which
a symmetry commuting with translations acts on the sharp states of the fixed momentum. -/
lemma IsLorentzCovariant.sectorAction_conj_of_mem_comap_stabilizer
    (g : (MulAction.stabilizer (LorentzGroup d) p).comap Λ) (hs : U g.1 ∈ symmetryGroup S)
    (Q : translationCentralizer S P) :
    sectorAction p ⟨(U g.1).conj Q, (h.conj_mem_translationCentralizer_iff hs).mpr Q.2⟩ =
      h.littleGroupRepresentation p g * sectorAction p Q *
        h.littleGroupRepresentation p g⁻¹ := by
  ext v
  simp only [coe_sectorAction_apply, LinearEquiv.conj_apply_apply, mul_apply_eq_comp,
    coe_littleGroupRepresentation_apply, InvMemClass.coe_inv, map_inv]
  rfl

/-- The action of an internal symmetry on the sharp states of a momentum commutes with the
action of the little group of that momentum. -/
lemma IsLorentzCovariant.commute_littleGroupRepresentation {Q : translationCentralizer S P}
    (hQ : ∀ g, (U g).conj (Q : Module.End ℂ H) = Q)
    (g : (MulAction.stabilizer (LorentzGroup d) p).comap Λ) :
    Commute (sectorAction p Q) (h.littleGroupRepresentation p g) := by
  rw [commute_iff_eq]
  ext v
  have he := LinearMap.congr_fun (hQ g.1) (U g.1 v)
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at he
  simpa using he.symm

end PairChannel
