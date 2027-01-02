/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.SectorMeanCharge
/-!

# The trace form of a momentum sector

## i. Overview

A symmetry `Q` commuting with the momentum operators acts on the sharp states of momentum `p`
through `sectorAction p Q` (Weinberg's `b(p)`). When the momentum has finite multiplicity, this
is a finite matrix. For two such symmetries `Q` and `R`, the trace of the product of their
matrices, divided by the number of states, is `sectorTraceForm p Q R`. Up to this normalization
it is Weinberg's `g(p)`. It is a symmetric bilinear form on the symmetries commuting with
translations, and it is invariant under commutators, like the Killing form of a Lie algebra.

When the block of scattering from the pairs of sharp momenta `p` and `k` to those of momenta `p'`
and `k'` is invertible, it makes the action of the symmetries on the incoming pairs similar to
their action on the outgoing pairs. Taking the trace of products, the trace form minus the
product of the two mean charges is conserved in such a scattering. So if every block of elastic
scattering on a mass shell is invertible, it is a collision invariant on the shell.

Consider the symmetries acting with zero trace on every sector of the shell. For these the trace
form itself is then a collision invariant. In two or more space dimensions and for a nonzero
mass, a continuous trace form of such symmetries is a linear function of the four-momentum plus
a constant. This is the step of the Coleman–Mandula theorem which starts on the semisimple part.

When the one-particle states carry an inner product and the symmetries are Hermitian, their
trace form is real, and the trace form of a symmetry with itself is the mean squared norm of its
action on an orthonormal basis of the sector. It is never negative, and it vanishes only when the
symmetry acts trivially on the sector. On a mass shell, the trace form of a Hermitian symmetry
with zero trace on every sector with itself is then a nonnegative affine function of the
four-momentum. Being nonnegative on the whole shell, its four-vector lies in the causal future of
the origin.

## ii. Key results

- `PairChannel.sectorTraceForm` : the trace form of the sharp states of a momentum.
- `PairChannel.sectorTraceForm_lie` : the trace form is invariant under commutators.
- `PairChannel.add_eq_add_sectorTraceForm_sub_of_bijective` : an invertible block of scattering
  conserves the sum of the trace forms minus the products of the mean charges.
- `PairChannel.isCollisionInvariant_sectorTraceForm` : for symmetries with zero trace on every
  sector of a mass shell, invertible elastic scattering makes the trace form a collision
  invariant.
- `PairChannel.exists_sectorTraceForm_eq_sum_mul_add` : such a continuous trace form is a linear
  function of the four-momentum plus a constant on the shell.
- `PairChannel.sectorTraceForm_im_eq_zero` : Hermitian symmetries have a real trace form.
- `PairChannel.sectorTraceForm_self_nonneg` : the trace form of a Hermitian symmetry with itself
  is never negative.
- `PairChannel.sectorTraceForm_self_eq_zero_iff` : this trace form vanishes exactly when the
  symmetry acts trivially on the sector.
- `PairChannel.exists_sectorTraceForm_self_eq_minkowskiProduct_add_and_nonneg` : on a mass
  shell this trace form is a nonnegative affine function of the four-momentum.
- `PairChannel.causallyFollows_zero_of_sectorTraceForm_self_eq_minkowskiProduct_add` : the
  four-vector of this affine function lies in the causal future of the origin.

## iii. Table of contents

- A. The trace form
- B. Pairs and invertible blocks of scattering
- C. Trace forms on a mass shell
- D. Hermitian symmetries

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem, the trace `g(p)` of products of the matrices `b(p)`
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

## A. The trace form

-/

/-- The trace form of the sharp states of momentum `p` on the symmetries commuting with
translations, the trace of the product of their actions on these states divided by their
number. -/
def sectorTraceForm (p : Lorentz.Vector d) : LinearMap.BilinForm ℂ (translationCentralizer S P) :=
  (Module.finrank ℂ (momentumSector P p) : ℂ)⁻¹ •
    ((LinearMap.mul ℂ (Module.End ℂ (momentumSector P p))).compl₁₂ (sectorAction p).toLinearMap
      (sectorAction p).toLinearMap).compr₂ (LinearMap.trace ℂ (momentumSector P p))

variable {p k p' k' : Lorentz.Vector d} {Q R T : translationCentralizer S P}

lemma sectorTraceForm_apply : sectorTraceForm p Q R =
    LinearMap.trace ℂ _ (sectorAction p Q * sectorAction p R) /
      Module.finrank ℂ (momentumSector P p) := by
  simp [sectorTraceForm, div_eq_inv_mul]

/-- The trace form of a sharp momentum sector is symmetric. -/
lemma sectorTraceForm_comm : sectorTraceForm p Q R = sectorTraceForm p R Q := by
  rw [sectorTraceForm_apply, sectorTraceForm_apply, LinearMap.trace_mul_comm]

/-- The trace form of a sharp momentum sector is invariant under commutators of symmetries
commuting with translations. -/
lemma sectorTraceForm_lie : sectorTraceForm p ⁅Q, R⁆ T = sectorTraceForm p Q ⁅R, T⁆ := by
  rw [sectorTraceForm_apply, sectorTraceForm_apply, LieHom.map_lie, LieHom.map_lie,
    LinearMap.trace_lie_mul_eq]

/-- The trace of the product of the actions of two symmetries on the sharp states of a momentum
is the number of states times their trace form. -/
lemma trace_sectorAction_mul (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    LinearMap.trace ℂ _ (sectorAction p Q * sectorAction p R) =
      Module.finrank ℂ (momentumSector P p) * sectorTraceForm p Q R := by
  rw [sectorTraceForm_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp)]

/-- A symmetry acting on a sharp momentum sector as a number has, with any other symmetry, the
trace form of this number times the mean charge of the other symmetry. -/
lemma sectorTraceForm_of_sectorAction_eq_smul_one {c : ℂ} (h : sectorAction p Q = c • 1) :
    sectorTraceForm p Q R = c * sectorMeanCharge p R := by
  rw [sectorTraceForm_apply, sectorMeanCharge_apply, h, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul, mul_div_assoc]

/-- The identity generator has, with any symmetry commuting with translations, the trace form of
the mean charge of this symmetry. -/
lemma sectorTraceForm_one_left :
    sectorTraceForm p (⟨1, one_mem_translationCentralizer⟩ : translationCentralizer S P) R =
      sectorMeanCharge p R := by
  rw [sectorTraceForm_of_sectorAction_eq_smul_one (c := 1) (by rw [sectorAction_one, one_smul]),
    one_mul]

/-- A conserved momentum component has, with any symmetry commuting with translations, the
trace form of this component of the momentum times the mean charge of the symmetry. -/
lemma sectorTraceForm_momentum_left {i : Fin 1 ⊕ Fin d} (hP : P i ∈ translationCentralizer S P) :
    sectorTraceForm p ⟨P i, hP⟩ R = (p i : ℂ) * sectorMeanCharge p R :=
  sectorTraceForm_of_sectorAction_eq_smul_one (sectorAction_momentum hP)

/-- The trace form of two symmetries on a sharp momentum sector minus the product of their mean
charges is the trace form of their actions with the mean charges removed. -/
lemma sectorTraceForm_sub_mul_sectorMeanCharge
    (hp : Module.finrank ℂ (momentumSector P p) ≠ 0) :
    sectorTraceForm p Q R - sectorMeanCharge p Q * sectorMeanCharge p R =
      LinearMap.trace ℂ _ ((sectorAction p Q - sectorMeanCharge p Q • 1) *
          (sectorAction p R - sectorMeanCharge p R • 1)) /
        Module.finrank ℂ (momentumSector P p) := by
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hp)
  have hn : (Module.finrank ℂ (momentumSector P p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, LinearMap.trace_one, trace_sectorAction hp, trace_sectorAction_mul hp, smul_eq_mul]
  field_simp
  ring

/-!

## B. Pairs and invertible blocks of scattering

-/

/-- On pairs of sharp momentum sectors, the trace of the product of the actions of two
symmetries is the number of pair states times the sum of the two trace forms and of the two
products of mean charges of different particles. -/
lemma trace_pairSectorAction_mul_eq_mul (hp : 0 < Module.finrank ℂ (momentumSector P p))
    (hk : 0 < Module.finrank ℂ (momentumSector P k)) :
    LinearMap.trace ℂ _ (pairSectorAction p k Q * pairSectorAction p k R) =
      (Module.finrank ℂ (momentumSector P p) * Module.finrank ℂ (momentumSector P k) : ℂ) *
        (sectorTraceForm p Q R + sectorTraceForm k Q R +
          sectorMeanCharge p Q * sectorMeanCharge k R +
          sectorMeanCharge k Q * sectorMeanCharge p R) := by
  have := Module.finite_of_finrank_pos hp
  have := Module.finite_of_finrank_pos hk
  rw [trace_pairSectorAction_mul, trace_sectorAction_mul hp.ne', trace_sectorAction_mul hk.ne',
    trace_sectorAction hp.ne', trace_sectorAction hp.ne', trace_sectorAction hk.ne',
    trace_sectorAction hk.ne']
  ring

variable (ht : ⨆ p, momentumSector P p = ⊤)

/-- When the block of scattering from two sharp momentum sectors to two others is invertible,
two symmetries commuting with translations conserve the sum of their trace forms and
of the products of mean charges of different particles. -/
lemma add_eq_add_sectorTraceForm_of_bijective (hp : 0 < Module.finrank ℂ (momentumSector P p))
    (hk : 0 < Module.finrank ℂ (momentumSector P k))
    (hB : Function.Bijective (sectorBlock ht S p k p' k')) (Q R : translationCentralizer S P) :
    sectorTraceForm p Q R + sectorTraceForm k Q R +
        sectorMeanCharge p Q * sectorMeanCharge k R + sectorMeanCharge k Q * sectorMeanCharge p R =
      sectorTraceForm p' Q R + sectorTraceForm k' Q R +
        sectorMeanCharge p' Q * sectorMeanCharge k' R +
        sectorMeanCharge k' Q * sectorMeanCharge p' R := by
  have hn := finrank_mul_eq_of_bijective ht hB
  have hpk : 0 < Module.finrank ℂ (momentumSector P p') *
      Module.finrank ℂ (momentumSector P k') := hn ▸ Nat.mul_pos hp hk
  have he := trace_pairSectorAction_mul_eq_mul (Q := Q) (R := R) (Nat.pos_of_mul_pos_right hpk)
    (Nat.pos_of_mul_pos_left hpk)
  rw [pairSectorAction_eq_conj_of_bijective ht hB Q, pairSectorAction_eq_conj_of_bijective ht hB R,
    Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, LinearMap.trace_conj',
    ← Module.End.mul_eq_comp, trace_pairSectorAction_mul_eq_mul hp hk] at he
  have hn' : (Module.finrank ℂ (momentumSector P p') *
      Module.finrank ℂ (momentumSector P k') : ℂ) =
      Module.finrank ℂ (momentumSector P p) * Module.finrank ℂ (momentumSector P k) := by
    exact_mod_cast hn
  rw [hn'] at he
  exact mul_left_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hk.ne')) he

/-- When the block of scattering from two sharp momentum sectors to two others is invertible,
two symmetries commuting with translations conserve the sum of their trace forms minus the
products of their mean charges. -/
lemma add_eq_add_sectorTraceForm_sub_of_bijective (hp : 0 < Module.finrank ℂ (momentumSector P p))
    (hk : 0 < Module.finrank ℂ (momentumSector P k))
    (hB : Function.Bijective (sectorBlock ht S p k p' k')) (Q R : translationCentralizer S P) :
    (sectorTraceForm p Q R - sectorMeanCharge p Q * sectorMeanCharge p R) +
        (sectorTraceForm k Q R - sectorMeanCharge k Q * sectorMeanCharge k R) =
      (sectorTraceForm p' Q R - sectorMeanCharge p' Q * sectorMeanCharge p' R) +
        (sectorTraceForm k' Q R - sectorMeanCharge k' Q * sectorMeanCharge k' R) := by
  have h := add_eq_add_sectorTraceForm_of_bijective ht hp hk hB Q R
  have hQ := add_eq_add_sectorMeanCharge_of_bijective ht hp hk hB Q
  have hR := add_eq_add_sectorMeanCharge_of_bijective ht hp hk hB R
  linear_combination h - (sectorMeanCharge p R + sectorMeanCharge k R) * hQ -
    (sectorMeanCharge p' Q + sectorMeanCharge k' Q) * hR

/-!

## C. Trace forms on a mass shell

-/

section MassShell

open Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}

/-- When every block of elastic scattering on a mass shell is invertible, the trace form of two
symmetries commuting with translations minus the product of their mean charges is a collision
invariant on the shell. -/
lemma isCollisionInvariant_sectorTraceForm_sub
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (Q R : translationCentralizer S P) :
    IsCollisionInvariant c m
      (fun p => sectorTraceForm p Q R - sectorMeanCharge p Q * sectorMeanCharge p R) :=
  fun _ _ _ _ hp hk hp' hk' h =>
    add_eq_add_sectorTraceForm_sub_of_bijective ht (hr _ hp) (hr _ hk) (hS hp hk hp' hk' h) Q R

/-- When every block of elastic scattering on a mass shell is invertible, the trace form of a
symmetry with zero trace on every sector of the shell with any symmetry commuting with
translations is a collision invariant on the shell. -/
lemma isCollisionInvariant_sectorTraceForm
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hQ : ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q) = 0)
    (R : translationCentralizer S P) :
    IsCollisionInvariant c m (fun p => sectorTraceForm p Q R) :=
  (isCollisionInvariant_sectorTraceForm_sub ht hr hS Q R).congr fun p hp => by
    dsimp only
    rw [(trace_sectorAction_eq_zero_iff (hr p hp).ne').mp (hQ p hp), zero_mul, sub_zero]

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
the continuous trace form of a symmetry with zero trace on every sector of the mass shell with
any symmetry commuting with translations is a linear function of the four-momentum plus a
constant on the shell. -/
lemma exists_sectorTraceForm_eq_sum_mul_add (hm : m ≠ 0) (hd : 2 ≤ d)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hQ : ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q) = 0)
    (R : translationCentralizer S P)
    (hc : ContinuousOn (fun p => sectorTraceForm p Q R) (massShell c m)) :
    ∃ a : Fin 1 ⊕ Fin d → ℂ, ∃ z : ℂ, ∀ p ∈ massShell c m,
      sectorTraceForm p Q R = ∑ μ, a μ * (p μ : ℂ) + z :=
  (isCollisionInvariant_sectorTraceForm ht hr hS hQ R).exists_eq_sum_mul_add hm hd hc

end MassShell

end Algebraic

/-!

## D. Hermitian symmetries

-/

section Hermitian

open scoped ComplexOrder InnerProductSpace

variable {H : Type*}
variable? [InnerProductOneParticleSpace H] => [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {d : ℕ} {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}
variable {p : Lorentz.Vector d} {Q R : translationCentralizer S P}

/-- Two Hermitian symmetries commuting with translations have a real trace form on the sharp
states of each momentum. -/
lemma sectorTraceForm_im_eq_zero (hQ : (Q : Module.End ℂ H).IsSymmetric)
    (hR : (R : Module.End ℂ H).IsSymmetric) : (sectorTraceForm p Q R).im = 0 := by
  by_cases hf : FiniteDimensional ℂ (momentumSector P p)
  · have h : starRingEnd ℂ (LinearMap.trace ℂ _ (sectorAction p Q * sectorAction p R)) =
        LinearMap.trace ℂ _ (sectorAction p R * sectorAction p Q) := by
      rw [trace_sectorAction_mul_eq_sum_inner hQ (stdOrthonormalBasis ℂ _),
        trace_sectorAction_mul_eq_sum_inner hR (stdOrthonormalBasis ℂ _), map_sum]
      simp only [inner_conj_symm]
    rw [LinearMap.trace_mul_comm (f := sectorAction p R)] at h
    rw [sectorTraceForm_apply, Complex.div_natCast_im, Complex.conj_eq_iff_im.mp h, zero_div]
  · rw [sectorTraceForm_apply, Module.finrank_of_not_finite hf, Nat.cast_zero, div_zero,
      Complex.zero_im]

/-- The trace form of a Hermitian symmetry with itself on the sharp states of a momentum is the
mean squared norm of its action on an orthonormal basis of these states. -/
lemma sectorTraceForm_self_eq_sum_norm_sq (hQ : (Q : Module.End ℂ H).IsSymmetric) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ (momentumSector P p)) :
    sectorTraceForm p Q Q = (((∑ i, ‖sectorAction p Q (b i)‖ ^ 2) /
      Module.finrank ℂ (momentumSector P p) : ℝ) : ℂ) := by
  rw [sectorTraceForm_apply, trace_sectorAction_mul_eq_sum_inner hQ b]
  simp only [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The trace form of a Hermitian symmetry with itself on the sharp states of a momentum is never
negative. -/
lemma sectorTraceForm_self_nonneg (hQ : (Q : Module.End ℂ H).IsSymmetric) :
    0 ≤ sectorTraceForm p Q Q := by
  by_cases hf : FiniteDimensional ℂ (momentumSector P p)
  · rw [sectorTraceForm_self_eq_sum_norm_sq hQ (stdOrthonormalBasis ℂ _)]
    exact Complex.zero_le_real.mpr (by positivity)
  · rw [sectorTraceForm_apply, Module.finrank_of_not_finite hf, Nat.cast_zero, div_zero]

/-- On a momentum of finite multiplicity, the trace form of a Hermitian symmetry with itself
vanishes exactly when the symmetry acts trivially on the sharp states of this momentum. -/
lemma sectorTraceForm_self_eq_zero_iff [FiniteDimensional ℂ (momentumSector P p)]
    (hQ : (Q : Module.End ℂ H).IsSymmetric) :
    sectorTraceForm p Q Q = 0 ↔ sectorAction p Q = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [sectorTraceForm_apply, h, zero_mul, map_zero, zero_div]⟩
  by_cases hn : Module.finrank ℂ (momentumSector P p) = 0
  · have := Module.finrank_zero_iff.mp hn
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  · rw [sectorTraceForm_self_eq_sum_norm_sq hQ (stdOrthonormalBasis ℂ _), Complex.ofReal_eq_zero,
      div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hn)] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h
    exact (stdOrthonormalBasis ℂ _).toBasis.ext fun i => Subtype.ext <| by
      simpa using h' i (Finset.mem_univ _)

/-- On a momentum of finite multiplicity, the trace form of a Hermitian symmetry with itself is
positive exactly when the symmetry acts nontrivially on the sharp states of this momentum. -/
lemma sectorTraceForm_self_pos_iff [FiniteDimensional ℂ (momentumSector P p)]
    (hQ : (Q : Module.End ℂ H).IsSymmetric) :
    0 < sectorTraceForm p Q Q ↔ sectorAction p Q ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, sectorTraceForm_self_eq_zero_iff hQ,
    and_iff_right (sectorTraceForm_self_nonneg hQ)]

section MassShell

open Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ} (ht : ⨆ p, momentumSector P p = ⊤)

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
the continuous trace form with itself of a Hermitian symmetry with zero trace on every sector of
the mass shell is a nonnegative affine function of the four-momentum on the shell. -/
lemma exists_sectorTraceForm_self_eq_minkowskiProduct_add_and_nonneg (hm : m ≠ 0) (hd : 2 ≤ d)
    (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hH : (Q : Module.End ℂ H).IsSymmetric)
    (hQ : ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q) = 0)
    (hc : ContinuousOn (fun p => sectorTraceForm p Q Q) (massShell c m)) :
    ∃ a : Lorentz.Vector d, ∃ b : ℝ, ∀ p ∈ massShell c m,
      sectorTraceForm p Q Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ) ∧ 0 ≤ ⟪a, p⟫ₘ + b := by
  obtain ⟨a, b, h⟩ := (isCollisionInvariant_iff_exists_eq_minkowskiProduct_add_const hm hd
    (Complex.continuous_re.comp_continuousOn hc)).mp
    ((isCollisionInvariant_sectorTraceForm ht hr hS hQ Q).comp_addMonoidHom Complex.reAddGroupHom)
  refine ⟨a, b, fun p hp => ?_⟩
  have he : sectorTraceForm p Q Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ) :=
    Complex.ext (by simpa using h p hp) (by simpa using sectorTraceForm_im_eq_zero hH hH)
  exact ⟨he, Complex.zero_le_real.mp (he ▸ sectorTraceForm_self_nonneg hH)⟩

/-- For a nonzero mass in at least one space dimension, when the trace form with itself of a
Hermitian symmetry commuting with translations is an affine function of the four-momentum on the
mass shell, its four-vector lies in the causal future of the origin. -/
lemma causallyFollows_zero_of_sectorTraceForm_self_eq_minkowskiProduct_add (hm : m ≠ 0)
    (hd : 1 ≤ d) (hH : (Q : Module.End ℂ H).IsSymmetric) {a : Lorentz.Vector d} {b : ℝ}
    (h : ∀ p ∈ massShell c m, sectorTraceForm p Q Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ)) :
    causallyFollows 0 a :=
  causallyFollows_zero_of_forall_mem_massShell_minkowskiProduct_add_nonneg hm hd fun p hp =>
    Complex.zero_le_real.mp (h p hp ▸ sectorTraceForm_self_nonneg hH)

/-- In two or more space dimensions, when elastic scattering of massive particles is invertible,
the continuous trace form with itself of a Hermitian symmetry with zero trace on every sector of
the mass shell is an affine function of the four-momentum on the shell, with a four-vector in the
causal future of the origin. -/
lemma exists_causallyFollows_zero_sectorTraceForm_self_eq_minkowskiProduct_add (hm : m ≠ 0)
    (hd : 2 ≤ d) (hr : ∀ p ∈ massShell c m, 0 < Module.finrank ℂ (momentumSector P p))
    (hS : ∀ ⦃p k p' k'⦄, p ∈ massShell c m → k ∈ massShell c m → p' ∈ massShell c m →
      k' ∈ massShell c m → p + k = p' + k' → Function.Bijective (sectorBlock ht S p k p' k'))
    (hH : (Q : Module.End ℂ H).IsSymmetric)
    (hQ : ∀ p ∈ massShell c m, LinearMap.trace ℂ _ (sectorAction p Q) = 0)
    (hc : ContinuousOn (fun p => sectorTraceForm p Q Q) (massShell c m)) :
    ∃ a : Lorentz.Vector d, ∃ b : ℝ, causallyFollows 0 a ∧
      ∀ p ∈ massShell c m, sectorTraceForm p Q Q = ((⟪a, p⟫ₘ + b : ℝ) : ℂ) := by
  obtain ⟨a, b, h⟩ :=
    exists_sectorTraceForm_self_eq_minkowskiProduct_add_and_nonneg ht hm hd hr hS hH hQ hc
  exact ⟨a, b, causallyFollows_zero_of_sectorTraceForm_self_eq_minkowskiProduct_add hm
    (by omega) hH fun p hp => (h p hp).1, fun p hp => (h p hp).1⟩

end MassShell

end Hermitian

end PairChannel
