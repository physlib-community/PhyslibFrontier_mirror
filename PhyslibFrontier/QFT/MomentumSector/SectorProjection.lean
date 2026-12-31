/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.PairSectorAction
/-!

# Projection onto a sharp momentum sector

## i. Overview

We assume that the sharp momentum states span the one-particle space. The momentum operators
then commute, and the one-particle space splits into its sharp momentum sectors. Every state
is a finite sum of sharp momentum states, one in each of finitely many sectors. The component
of momentum `p` defines a projection onto the sector at `p`. This is the algebraic form of the
projection onto a sharp momentum that Weinberg uses to restrict a symmetry to a sector.

A symmetry commuting with translations maps each sector into itself. Projecting after the
symmetry acts is then the same as letting `sectorAction p Q` act on the projected state.
On pairs, the projection onto two sharp momenta takes the total charge to
`pairSectorAction p k Q`.

## ii. Key results

- `PairChannel.sectorProjection` : the projection onto a sharp momentum sector.
- `PairChannel.sectorProjection_comp_coe` : projection intertwines a symmetry with its
  action on the sector.
- `PairChannel.map_sectorProjection_comp_totalCharge` : the same for the total charge on pairs.

## iii. Table of contents

- A. The projection onto a sector
- B. Symmetries commuting with translations

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum [ref: mandula2015_scholarpedia].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}

/-!

## A. The projection onto a sector

-/

/-- The component of sharp momentum `p` of a one-particle state, when the sharp momentum
states span the one-particle space. -/
def sectorProjection (ht : ⨆ p, momentumSector P p = ⊤) (p : Lorentz.Vector d) :
    H →ₗ[ℂ] momentumSector P p :=
  Submodule.projectionOnto _ _ (isCompl_momentumSector ht p)

variable (ht : ⨆ p, momentumSector P p = ⊤) {p q : Lorentz.Vector d} {v w : H}
variable {V : Type*} {C : PairChannel V H} {k : V → Lorentz.Vector d}

/-- A sharp state of momentum `p` is its own component of momentum `p`. -/
lemma sectorProjection_apply_of_mem (hv : v ∈ momentumSector P p) :
    sectorProjection ht p v = ⟨v, hv⟩ :=
  Submodule.projectionOnto_apply_of_mem_left _ hv

@[simp]
lemma sectorProjection_apply_coe (v : momentumSector P p) :
    sectorProjection ht p v = v :=
  Submodule.projectionOnto_apply_left _ v

/-- A sharp state has no component at any other momentum. -/
lemma sectorProjection_apply_of_mem_of_ne (hv : v ∈ momentumSector P q) (hne : q ≠ p) :
    sectorProjection ht p v = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff _).mpr
    (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hne hv))

lemma sectorProjection_comp_subtype :
    sectorProjection ht p ∘ₗ (momentumSector P p).subtype = LinearMap.id := by
  ext v
  simp

/-- A one-particle operator mapping each sharp momentum sector into itself acts on the
component of each momentum separately. -/
lemma sectorProjection_comp_of_mapsTo {f : Module.End ℂ H}
    (hf : ∀ q, Set.MapsTo f (momentumSector P q) (momentumSector P q)) :
    sectorProjection ht p ∘ₗ f = f.restrict (hf p) ∘ₗ sectorProjection ht p := by
  refine ext_of_iSup_momentumSector_eq_top ht fun q v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hq : q = p
  · subst hq
    rw [sectorProjection_apply_of_mem ht hv, sectorProjection_apply_of_mem ht (hf q hv)]
    rfl
  · rw [sectorProjection_apply_of_mem_of_ne ht hv hq,
      sectorProjection_apply_of_mem_of_ne ht (hf q hv) hq, map_zero]

/-- A sharp incoming state has no component at any momentum other than its own. -/
lemma sectorProjection_ket_of_ne (hk : ∀ i, C.IsDiagonal (P i) (fun a => k a i)) {a : V}
    (hne : k a ≠ p) : sectorProjection ht p (C.ket a) = 0 :=
  sectorProjection_apply_of_mem_of_ne ht (ket_mem_momentumSector hk a) hne

/-!

## B. Symmetries commuting with translations

-/

variable {S : Module.End ℂ (H ⊗[ℂ] H)}

/-- Projecting onto a sharp momentum after a symmetry commuting with translations acts is the
same as letting the symmetry act on the projected state through its action on the sector. -/
lemma sectorProjection_comp_coe (Q : translationCentralizer S P) :
    sectorProjection ht p ∘ₗ (Q : Module.End ℂ H) = sectorAction p Q ∘ₗ sectorProjection ht p :=
  sectorProjection_comp_of_mapsTo ht fun q => mapsTo_momentumSector Q.2 q

/-- Projecting a two-particle state onto sharp momenta `p` and `k` after the total charge of a
symmetry commuting with translations acts is the same as letting the symmetry act on the
projected pair through each particle's sector. -/
lemma map_sectorProjection_comp_totalCharge (Q : translationCentralizer S P)
    (p k : Lorentz.Vector d) :
    TensorProduct.map (sectorProjection ht p) (sectorProjection ht k) ∘ₗ
        totalCharge (Q : Module.End ℂ H) =
      pairSectorAction p k Q ∘ₗ
        TensorProduct.map (sectorProjection ht p) (sectorProjection ht k) := by
  apply TensorProduct.ext'
  intro u v
  have hp := LinearMap.congr_fun (sectorProjection_comp_coe ht (p := p) Q) u
  have hk := LinearMap.congr_fun (sectorProjection_comp_coe ht (p := k) Q) v
  simp only [LinearMap.comp_apply] at hp hk
  simp [totalCharge_tmul, pairSectorAction_tmul, hp, hk]

end PairChannel
