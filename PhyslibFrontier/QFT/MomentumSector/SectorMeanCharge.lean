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

When the one-particle states carry an inner product, the mean charge of a Hermitian symmetry is
real. On the shell it is then the Minkowski product of a real four-vector with the four-momentum,
plus a real constant. A Hermitian symmetry is a real combination of Hermitian momentum operators
and the identity, plus a Hermitian symmetry with zero trace on every sector of the shell.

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
- `PairChannel.sectorMeanCharge_im_eq_zero` : a Hermitian symmetry has a real mean charge.
- `PairChannel.exists_sectorMeanCharge_eq_minkowskiProduct_add_of_isSymmetric` : on a mass shell
  this mean charge is a real affine function of the four-momentum.
- `PairChannel.exists_eq_sum_smul_momentum_add_smul_one_add_of_isSymmetric` : a Hermitian
  symmetry is a real combination of the momentum operators and the identity, plus a Hermitian
  symmetry with zero trace on every sector of the shell.

## iii. Table of contents

- A. The mean charge
- B. Pairs and invertible blocks of scattering
- C. Mean charges on a mass shell
- D. Hermitian symmetries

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

section Algebraic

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
      sectorMeanCharge p Q = ∑ μ, a μ * (p μ : ℂ) + z :=
  (isCollisionInvariant_sectorMeanCharge ht hr hS Q).exists_eq_sum_mul_add hm hd hc

/-- A symmetry whose mean charge on the mass shell is a combination of the components of the
four-momentum plus a constant has zero trace on every sector of the shell once the same
combination of the momentum operators and the identity is removed. -/
lemma trace_sectorAction_sub_sum_smul_momentum_sub_smul_one_eq_zero
    (hP : ∀ i, P i ∈ translationCentralizer S P)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    {a : Fin 1 ⊕ Fin d → ℂ} {z : ℂ}
    (h : ∀ p ∈ massShell c m, sectorMeanCharge p Q = ∑ μ, a μ * (p μ : ℂ) + z)
    (hp : p ∈ massShell c m) :
    LinearMap.trace ℂ _ (sectorAction p
      (Q - (∑ μ, a μ • (⟨P μ, hP μ⟩ : translationCentralizer S P) +
        z • (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P)))) = 0 := by
  have hp0 := (hr p hp).ne'
  rw [trace_sectorAction_eq_zero_iff hp0, map_sub, map_add, map_sum, map_smul,
    sectorMeanCharge_one hp0, h p hp]
  simp only [map_smul, sectorMeanCharge_momentum (hP _) hp0, smul_eq_mul, mul_one, sub_self]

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
  exact ⟨a, z, _, (add_sub_cancel _ _).symm, fun p hp =>
    trace_sectorAction_sub_sum_smul_momentum_sub_smul_one_eq_zero hP hr h hp⟩

end MassShell

end Algebraic

/-!

## D. Hermitian symmetries

-/

section Hermitian

variable {H : Type*}
variable? [InnerProductOneParticleSpace H] => [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {d : ℕ} {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}

/-- A Hermitian symmetry commuting with translations has a real mean charge on the sharp states
of each momentum. -/
lemma sectorMeanCharge_im_eq_zero {Q : translationCentralizer S P}
    (hQ : (Q : Module.End ℂ H).IsSymmetric) (p : Lorentz.Vector d) :
    (sectorMeanCharge p Q).im = 0 := by
  by_cases hf : FiniteDimensional ℂ (momentumSector P p)
  · rw [sectorMeanCharge_apply, (isSymmetric_sectorAction hQ p).trace_eq_sum_eigenvalues rfl]
    simp [Complex.div_natCast_im]
  · rw [sectorMeanCharge_apply, Module.finrank_of_not_finite hf, Nat.cast_zero, div_zero,
      Complex.zero_im]

section MassShell

open Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ} {Q : translationCentralizer S P}
variable (ht : ⨆ p, momentumSector P p = ⊤)

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
the continuous mean charge of a Hermitian symmetry commuting with translations is a real linear
function of the four-momentum plus a real constant on the mass shell. -/
lemma exists_sectorMeanCharge_eq_sum_mul_add_of_isSymmetric (hm : m ≠ 0) (hd : 2 ≤ d)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hH : (Q : Module.End ℂ H).IsSymmetric)
    (hc : ContinuousOn (fun p => sectorMeanCharge p Q) (massShell c m)) :
    ∃ a : Fin 1 ⊕ Fin d → ℝ, ∃ z : ℝ, ∀ p ∈ massShell c m,
      sectorMeanCharge p Q = ∑ μ, (a μ : ℂ) * (p μ : ℂ) + z := by
  obtain ⟨a, z, h⟩ := exists_sectorMeanCharge_eq_sum_mul_add ht hm hd hr hS Q hc
  refine ⟨fun μ => (a μ).re, z.re, fun p hp => Complex.ext ?_ ?_⟩
  · simp [h p hp, Complex.re_sum]
  · simp [sectorMeanCharge_im_eq_zero hH p, Complex.im_sum]

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
the continuous mean charge of a Hermitian symmetry commuting with translations is the Minkowski
product of a real four-vector with the four-momentum plus a real constant on the mass shell. -/
lemma exists_sectorMeanCharge_eq_minkowskiProduct_add_of_isSymmetric (hm : m ≠ 0) (hd : 2 ≤ d)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hH : (Q : Module.End ℂ H).IsSymmetric)
    (hc : ContinuousOn (fun p => sectorMeanCharge p Q) (massShell c m)) :
    ∃ a : Lorentz.Vector d, ∃ b : ℝ, ∀ p ∈ massShell c m,
      sectorMeanCharge p Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ) := by
  obtain ⟨a, b, h⟩ := (isCollisionInvariant_iff_exists_eq_minkowskiProduct_add_const hm hd
    (Complex.continuous_re.comp_continuousOn hc)).mp
    ((isCollisionInvariant_sectorMeanCharge ht hr hS Q).comp_addMonoidHom Complex.reAddGroupHom)
  exact ⟨a, b, fun p hp =>
    Complex.ext (by simpa using h p hp) (by simpa using sectorMeanCharge_im_eq_zero hH p)⟩

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible
and the momentum operators are Hermitian, every Hermitian symmetry commuting with translations
with a continuous mean charge is a real combination of the momentum operators and the identity
plus a Hermitian symmetry with zero trace on every sector of the mass shell. -/
lemma exists_eq_sum_smul_momentum_add_smul_one_add_of_isSymmetric (hm : m ≠ 0) (hd : 2 ≤ d)
    (hP : ∀ i, P i ∈ translationCentralizer S P) (hPH : ∀ i, (P i).IsSymmetric)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hH : (Q : Module.End ℂ H).IsSymmetric)
    (hc : ContinuousOn (fun p => sectorMeanCharge p Q) (massShell c m)) :
    ∃ a : Fin 1 ⊕ Fin d → ℝ, ∃ z : ℝ, ∃ Q₀ : translationCentralizer S P,
      Q = ∑ μ, (a μ : ℂ) • (⟨P μ, hP μ⟩ : translationCentralizer S P) +
        (z : ℂ) • (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) + Q₀ ∧
      (Q₀ : Module.End ℂ H).IsSymmetric ∧
      ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q₀) = 0 := by
  obtain ⟨a, z, h⟩ := exists_sectorMeanCharge_eq_sum_mul_add_of_isSymmetric ht hm hd hr hS hH hc
  refine ⟨a, z, _, (add_sub_cancel _ _).symm, ?_, fun p hp =>
    trace_sectorAction_sub_sum_smul_momentum_sub_smul_one_eq_zero hP hr h hp⟩
  simp only [AddSubgroupClass.coe_sub, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum,
    SetLike.val_smul]
  exact hH.sub ((Finset.sum_induction _ LinearMap.IsSymmetric (fun _ _ => .add) .zero
    fun μ _ => (hPH μ).smul (Complex.conj_ofReal _)).add
    (LinearMap.IsSymmetric.one.smul (Complex.conj_ofReal _)))

end MassShell

end Hermitian

end PairChannel
