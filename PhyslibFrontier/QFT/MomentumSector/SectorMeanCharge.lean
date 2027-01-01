/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.SectorBlock
public import Mathlib.LinearAlgebra.Trace
/-!

# The mean charge of a momentum sector

## i. Overview

A symmetry `Q` commuting with the momentum operators acts on the sharp states of momentum `p`
through `sectorAction p Q` (Weinberg's `b(p)`). When the momentum has finite multiplicity, this
is a finite matrix. Its trace divided by the number of states is `sectorMeanCharge p Q`, the
mean of its eigenvalues. It is the part of `sectorAction p Q` proportional to the identity. The
commutator of two symmetries has zero mean charge. So the mean charge sees only the abelian part
of the symmetry algebra, and none of its semisimple part.

When the block of scattering from the pairs of sharp momenta `p` and `k` to those of momenta `p'`
and `k'` is invertible, it makes the action of `Q` on the incoming pairs similar to its action on
the outgoing pairs. Taking traces, the mean charges of the two incoming particles add up to those
of the two outgoing particles. So if every block of elastic scattering on a mass shell is
invertible, the mean charge is a collision invariant on the shell.

In two or more space dimensions and for a nonzero mass, a continuous collision invariant is a
linear function of the four-momentum plus a constant. Every symmetry commuting with translations
is then a combination of the momentum operators and the identity, plus a symmetry acting on every
sector of the shell with zero trace. This is the abelian half of the Coleman–Mandula theorem for
momenta of any finite multiplicity. It leaves the symmetries with zero trace on each sector, the
semisimple part.

## ii. Key results

- `PairChannel.sectorMeanCharge` : the mean charge of the sharp states of a momentum.
- `PairChannel.sectorMeanCharge_lie` : commutators have zero mean charge.
- `PairChannel.add_eq_add_sectorMeanCharge_of_bijective` : an invertible block of scattering
  conserves the sum of the mean charges.
- `PairChannel.isCollisionInvariant_sectorMeanCharge` : invertible elastic scattering on a mass
  shell makes the mean charge a collision invariant.
- `PairChannel.exists_eq_sum_smul_momentum_add_smul_one_add` : every symmetry commuting with
  translations is a combination of the momentum operators and the identity, plus a symmetry with
  zero trace on every sector of the shell.

## iii. Table of contents

- A. The mean charge
- B. Pairs and invertible blocks of scattering
- C. Mean charges on a mass shell

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the Lie algebra of the matrices `b(p)` and its abelian part
  [ref: weinberg2000_qft3].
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
variable {d : ℕ} {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}

/-!

## A. The mean charge

-/

/-- The mean charge of the sharp states of momentum `p` under a symmetry commuting with
translations, the trace of its action on these states divided by their number. -/
def sectorMeanCharge (p : Lorentz.Vector d) : translationCentralizer S P →ₗ[ℂ] ℂ :=
  (Module.finrank ℂ (momentumSector P p) : ℂ)⁻¹ •
    (LinearMap.trace ℂ (momentumSector P p) ∘ₗ (sectorAction p).toLinearMap)

variable {p k p' k' : Lorentz.Vector d} {Q R : translationCentralizer S P}

lemma sectorMeanCharge_apply : sectorMeanCharge p Q =
    LinearMap.trace ℂ _ (sectorAction p Q) / Module.finrank ℂ (momentumSector P p) := by
  simp [sectorMeanCharge, div_eq_inv_mul]

/-- The commutator of two symmetries commuting with translations has zero mean charge on every
sharp momentum sector. -/
lemma sectorMeanCharge_lie : sectorMeanCharge p ⁅Q, R⁆ = 0 := by
  rw [sectorMeanCharge_apply, LieHom.map_lie, LinearMap.trace_lie, zero_div]

/-- On a nonzero sharp momentum sector, the trace of the action of a symmetry commuting with
translations is the number of states times their mean charge. -/
lemma trace_sectorAction (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    LinearMap.trace ℂ _ (sectorAction p Q) =
      Module.finrank ℂ (momentumSector P p) * sectorMeanCharge p Q := by
  rw [sectorMeanCharge_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp)]

/-- A symmetry acting on a nonzero sharp momentum sector as a number has this number as its mean
charge there. -/
lemma sectorMeanCharge_eq_of_sectorAction_eq_smul_one {c : ℂ}
    (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) (h : sectorAction p Q = c • 1) :
    sectorMeanCharge p Q = c := by
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hp)
  rw [sectorMeanCharge_apply, h, map_smul, LinearMap.trace_one, smul_eq_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp)]

/-- The mean charge of a conserved momentum component on a nonzero sharp momentum sector is that
component of the momentum. -/
lemma sectorMeanCharge_momentum {i : Fin 1 ⊕ Fin d} (hP : P i ∈ translationCentralizer S P)
    (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    sectorMeanCharge p ⟨P i, hP⟩ = (p i : ℂ) :=
  sectorMeanCharge_eq_of_sectorAction_eq_smul_one hp (sectorAction_momentum hP)

/-- The identity generator has mean charge one on every nonzero sharp momentum sector. -/
lemma sectorMeanCharge_one (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    sectorMeanCharge p (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) = 1 := by
  rw [sectorMeanCharge_eq_of_sectorAction_eq_smul_one hp (c := 1)]
  rw [sectorAction_one, one_smul]

/-- On a nonzero sharp momentum sector, a symmetry commuting with translations has zero trace
exactly when its mean charge vanishes. -/
lemma trace_sectorAction_eq_zero_iff (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    LinearMap.trace ℂ _ (sectorAction p Q) = 0 ↔ sectorMeanCharge p Q = 0 := by
  rw [trace_sectorAction hp, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr hp)]

/-- Removing its mean charge from the action of a symmetry on a nonzero sharp momentum sector
leaves an action with zero trace. -/
lemma trace_sectorAction_sub_sectorMeanCharge (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    LinearMap.trace ℂ _ (sectorAction p Q - sectorMeanCharge p Q • 1) = 0 := by
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hp)
  rw [map_sub, map_smul, LinearMap.trace_one, trace_sectorAction hp, smul_eq_mul, mul_comm,
    sub_self]

/-!

## B. Pairs and invertible blocks of scattering

-/

/-- On pairs of nonzero sharp momentum sectors, the trace of the action of a symmetry is the
number of pair states times the sum of the two mean charges. -/
lemma trace_pairSectorAction_eq_mul (hp : 0 < Module.finrank ℂ (momentumSector P p))
    (hk : 0 < Module.finrank ℂ (momentumSector P k)) :
    LinearMap.trace ℂ _ (pairSectorAction p k Q) =
      (Module.finrank ℂ (momentumSector P p) * Module.finrank ℂ (momentumSector P k) : ℂ) *
        (sectorMeanCharge p Q + sectorMeanCharge k Q) := by
  have := Module.finite_of_finrank_pos hp
  have := Module.finite_of_finrank_pos hk
  rw [trace_pairSectorAction, trace_sectorAction hp.ne', trace_sectorAction hk.ne']
  ring

variable (ht : ⨆ p, momentumSector P p = ⊤)

/-- When the block of scattering from two nonzero sharp momentum sectors to two others is
invertible, a symmetry commuting with translations conserves the sum of the mean charges. -/
lemma add_eq_add_sectorMeanCharge_of_bijective (hp : 0 < Module.finrank ℂ (momentumSector P p))
    (hk : 0 < Module.finrank ℂ (momentumSector P k))
    (hB : Function.Bijective (sectorBlock ht S p k p' k')) (Q : translationCentralizer S P) :
    sectorMeanCharge p Q + sectorMeanCharge k Q =
      sectorMeanCharge p' Q + sectorMeanCharge k' Q := by
  have hn := finrank_mul_eq_of_bijective ht hB
  have hpk : 0 < Module.finrank ℂ (momentumSector P p') *
      Module.finrank ℂ (momentumSector P k') := hn ▸ Nat.mul_pos hp hk
  have he := trace_pairSectorAction_eq_mul (Q := Q) (Nat.pos_of_mul_pos_right hpk)
    (Nat.pos_of_mul_pos_left hpk)
  rw [pairSectorAction_eq_conj_of_bijective ht hB, LinearMap.trace_conj',
    trace_pairSectorAction_eq_mul hp hk] at he
  have hn' : (Module.finrank ℂ (momentumSector P p') *
      Module.finrank ℂ (momentumSector P k') : ℂ) =
      Module.finrank ℂ (momentumSector P p) * Module.finrank ℂ (momentumSector P k) := by
    exact_mod_cast hn
  rw [hn'] at he
  exact mul_left_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hk.ne')) he

/-!

## C. Mean charges on a mass shell

-/

section MassShell

open Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}

/-- When every block of elastic scattering on a mass shell is invertible, the mean charge of a
symmetry commuting with translations is a collision invariant on the shell. -/
lemma isCollisionInvariant_sectorMeanCharge
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (Q : translationCentralizer S P) :
    IsCollisionInvariant c m (fun p => sectorMeanCharge p Q) :=
  fun _ _ _ _ hp hk hp' hk' h =>
    add_eq_add_sectorMeanCharge_of_bijective ht (hr _ hp) (hr _ hk) (hS hp hk hp' hk' h) Q

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
the continuous mean charge of a symmetry commuting with translations is a linear function of the
four-momentum plus a constant on the mass shell. -/
lemma exists_sectorMeanCharge_eq_sum_mul_add (hm : m ≠ 0) (hd : 2 ≤ d)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (Q : translationCentralizer S P)
    (hc : ContinuousOn (fun p => sectorMeanCharge p Q) (massShell c m)) :
    ∃ a : Fin 1 ⊕ Fin d → ℂ, ∃ z : ℂ, ∀ p ∈ massShell c m,
      sectorMeanCharge p Q = ∑ μ, a μ * (p μ : ℂ) + z := by
  obtain ⟨f, z, hf⟩ :=
    (isCollisionInvariant_iff_exists_eq_continuousLinearMap_add_const hm hd hc).mp
      (isCollisionInvariant_sectorMeanCharge ht hr hS Q)
  refine ⟨fun μ => f (basis μ), z, fun p hp => ?_⟩
  rw [hf p hp]
  congr 1
  conv_lhs => rw [← basis.sum_repr p]
  simp only [map_sum, map_smul, basis_repr_apply, Complex.real_smul, mul_comm]

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
every symmetry commuting with translations with a continuous mean charge is a combination of the
momentum operators and the identity plus a symmetry with zero trace on every sector of the mass
shell. -/
lemma exists_eq_sum_smul_momentum_add_smul_one_add (hm : m ≠ 0) (hd : 2 ≤ d)
    (hP : ∀ i, P i ∈ translationCentralizer S P)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (Q : translationCentralizer S P)
    (hc : ContinuousOn (fun p => sectorMeanCharge p Q) (massShell c m)) :
    ∃ a : Fin 1 ⊕ Fin d → ℂ, ∃ z : ℂ, ∃ Q₀ : translationCentralizer S P,
      Q = ∑ μ, a μ • (⟨P μ, hP μ⟩ : translationCentralizer S P) +
        z • (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) + Q₀ ∧
      ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q₀) = 0 := by
  obtain ⟨a, z, h⟩ := exists_sectorMeanCharge_eq_sum_mul_add ht hm hd hr hS Q hc
  refine ⟨a, z, Q - (∑ μ, a μ • (⟨P μ, hP μ⟩ : translationCentralizer S P) +
    z • (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P)),
    (add_sub_cancel _ _).symm, fun p hp => ?_⟩
  have hp0 := (hr p hp).ne'
  rw [trace_sectorAction_eq_zero_iff hp0, map_sub, map_add, map_sum, map_smul,
    sectorMeanCharge_one hp0, h p hp]
  simp only [map_smul, sectorMeanCharge_momentum (hP _) hp0, smul_eq_mul, mul_one, sub_self]

end MassShell

end PairChannel
