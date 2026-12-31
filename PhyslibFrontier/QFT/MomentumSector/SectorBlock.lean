/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.SectorProjection
/-!

# Scattering between pairs of sharp momentum sectors

## i. Overview

We assume that the sharp momentum states span the one-particle space. The two-particle
scattering operator `S` then has a block from the pairs with sharp momenta `p` and `k` to the
pairs with sharp momenta `p'` and `k'`. It sends a sharp incoming pair to the component of the
scattered state at the outgoing momenta. These blocks are the scattering matrix elements
between sharp momenta that Weinberg works with, keeping the spin and species labels as a
matrix.

A symmetry commuting with translations acts on each pair of sectors through
`pairSectorAction p k Q`. Since it commutes with scattering, every block intertwines its
action on the incoming pair with its action on the outgoing pair. For conserved momentum
components this gives momentum conservation in each block. For a symmetry acting on each
sector as a number, a nonzero block conserves the sum of the two numbers. This is the
condition on elastic scattering from which the Coleman–Mandula theorem constrains these
numbers along a mass shell.

## ii. Key results

- `PairChannel.sectorBlock` : the block of scattering between pairs of sharp momenta.
- `PairChannel.pairSectorAction_comp_sectorBlock` : symmetries commuting with translations
  intertwine every block.
- `PairChannel.sectorBlock_eq_zero_of_add_ne` : momentum conservation in each block.
- `PairChannel.add_eq_add_of_sectorBlock_ne_zero` : conservation of a charge acting on each
  sector as a number.

## iii. Table of contents

- A. Blocks of the scattering operator
- B. Symmetries commuting with translations

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].
* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum in elastic scattering
  [ref: mandula2015_scholarpedia].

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

## A. Blocks of the scattering operator

-/

/-- The block of the two-particle scattering operator `S` from the pairs with sharp momenta
`p` and `k` to the pairs with sharp momenta `p'` and `k'`, when the sharp momentum states span
the one-particle space. -/
def sectorBlock (ht : ⨆ p, momentumSector P p = ⊤) (S : Module.End ℂ (H ⊗[ℂ] H))
    (p k p' k' : Lorentz.Vector d) :
    momentumSector P p ⊗[ℂ] momentumSector P k →ₗ[ℂ]
      momentumSector P p' ⊗[ℂ] momentumSector P k' :=
  TensorProduct.map (sectorProjection ht p') (sectorProjection ht k') ∘ₗ S ∘ₗ
    TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype

variable (ht : ⨆ p, momentumSector P p = ⊤) {S : Module.End ℂ (H ⊗[ℂ] H)}
variable {p k p' k' : Lorentz.Vector d}

lemma sectorBlock_tmul (u : momentumSector P p) (v : momentumSector P k) :
    sectorBlock ht S p k p' k' (u ⊗ₜ[ℂ] v) =
      TensorProduct.map (sectorProjection ht p') (sectorProjection ht k')
        (S ((u : H) ⊗ₜ[ℂ] (v : H))) := rfl

/-!

## B. Symmetries commuting with translations

-/

/-- Every block of scattering between pairs of sharp momenta intertwines the action of a
symmetry commuting with translations on the incoming pair with its action on the outgoing
pair. -/
lemma pairSectorAction_comp_sectorBlock (Q : translationCentralizer S P) :
    pairSectorAction p' k' Q ∘ₗ sectorBlock ht S p k p' k' =
      sectorBlock ht S p k p' k' ∘ₗ pairSectorAction p k Q := by
  refine LinearMap.ext fun x => ?_
  have h₁ := LinearMap.congr_fun (map_sectorProjection_comp_totalCharge ht Q p' k')
    (S (TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype x))
  have h₂ := LinearMap.congr_fun (translationCentralizer_le_symmetryAlgebra Q.2 :).eq
    (TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype x)
  have h₃ := LinearMap.congr_fun (totalCharge_comp_map_subtype (p := p) (k := k) Q) x
  simp only [LinearMap.comp_apply, mul_apply_eq_comp] at h₁ h₂ h₃
  simp only [sectorBlock, LinearMap.comp_apply]
  rw [← h₁, ← h₂, h₃]

/-- A symmetry commuting with translations and acting on each sharp momentum sector as a
number conserves the sum of these numbers in every nonzero block of scattering. -/
lemma add_eq_add_of_sectorBlock_ne_zero (Q : translationCentralizer S P) {c₁ c₂ c₃ c₄ : ℂ}
    (h₁ : sectorAction p Q = c₁ • 1) (h₂ : sectorAction k Q = c₂ • 1)
    (h₃ : sectorAction p' Q = c₃ • 1) (h₄ : sectorAction k' Q = c₄ • 1)
    (hB : sectorBlock ht S p k p' k' ≠ 0) : c₁ + c₂ = c₃ + c₄ := by
  have he := pairSectorAction_comp_sectorBlock ht (p := p) (k := k) (p' := p') (k' := k') Q
  rw [pairSectorAction_eq_smul_one h₁ h₂, pairSectorAction_eq_smul_one h₃ h₄,
    LinearMap.smul_comp, LinearMap.comp_smul, Module.End.one_eq_id, LinearMap.id_comp,
    Module.End.one_eq_id, LinearMap.comp_id] at he
  obtain ⟨x, hx⟩ : ∃ x, sectorBlock ht S p k p' k' x ≠ 0 := by
    by_contra! h
    exact hB (LinearMap.ext h)
  exact (smul_left_injective ℂ hx (LinearMap.congr_fun he x)).symm

/-- A block of scattering vanishes when one conserved momentum component of the incoming pair
differs from that of the outgoing pair. -/
lemma sectorBlock_eq_zero_of_ne {i : Fin 1 ⊕ Fin d} (hP : P i ∈ translationCentralizer S P)
    (hne : (p + k) i ≠ (p' + k') i) : sectorBlock ht S p k p' k' = 0 := by
  by_contra hB
  have he := add_eq_add_of_sectorBlock_ne_zero ht ⟨P i, hP⟩ (sectorAction_momentum hP)
    (sectorAction_momentum hP) (sectorAction_momentum hP) (sectorAction_momentum hP) hB
  exact hne (by simpa using (by exact_mod_cast he : p i + k i = p' i + k' i))

/-- When the momentum operators are conserved and commute, scattering has no block between
pairs of sharp momenta with different total momenta. -/
lemma sectorBlock_eq_zero_of_add_ne (hP : ∀ i, P i ∈ translationCentralizer S P)
    (hne : p + k ≠ p' + k') : sectorBlock ht S p k p' k' = 0 := by
  by_contra hB
  exact hne (by
    ext i
    by_contra hi
    exact hB (sectorBlock_eq_zero_of_ne ht (hP i) hi))

end PairChannel
