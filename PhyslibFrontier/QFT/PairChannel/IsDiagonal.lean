/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairChannel.Amplitude
public import PhyslibFrontier.QFT.PairChannel.TotalCharge
public import PhyslibFrontier.QFT.TwoToTwoKinematics.AllowedCharges
/-!

# Diagonal symmetries of pair scattering

## i. Overview

A diagonal generator acts from the left on kets and from the right on bras.
Its additive action gives the charge defect in the matrix element of the commutator.
Conversely, selection on momentum-conserving configurations suffices for commutation
if scattering conserves momentum and the external states detect every matrix element.

## ii. Key results

- `PairChannel.respectsCharge_of_commute` : operator selection rule.
- `PairChannel.commute_iff` : converse for complete external states.

## iii. Table of contents

- A. Additive generators
- B. Symmetry and selection

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

open TwoToTwoKinematics

/-!

## A. Additive generators

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {V : Type*} (C : PairChannel V H) (S : Module.End ℂ (H ⊗[ℂ] H))
variable (Q : Module.End ℂ H) (q : V → ℝ)

/-- A one-particle generator `Q` acts diagonally on both sets of external states
with the same real charge function `q`. -/
structure IsDiagonal : Prop where
  /-- Right eigenstate equation for an incoming ket. -/
  onKet : ∀ p, Q (C.ket p) = (q p : ℂ) • C.ket p
  /-- Left eigenstate equation for an outgoing bra. -/
  onBra : ∀ p u, C.bra p (Q u) = (q p : ℂ) * C.bra p u

variable {C Q q}

/-- The charge of an incoming pair is the sum of its one-particle charges. -/
lemma IsDiagonal.totalCharge_incoming (h : C.IsDiagonal Q q) (p r : V) :
    totalCharge Q (C.incoming p r) = ((q p + q r : ℝ) : ℂ) • C.incoming p r := by
  rw [incoming, totalCharge_tmul, h.onKet, h.onKet, Complex.ofReal_add, add_smul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']

/-- The outgoing pair bra is a left eigenstate with the sum of the two charges. -/
lemma IsDiagonal.outgoing_totalCharge (h : C.IsDiagonal Q q) (s t : V) (w : H ⊗[ℂ] H) :
    C.outgoing s t (totalCharge Q w) = ((q s + q t : ℝ) : ℂ) * C.outgoing s t w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [totalCharge_tmul, map_add, outgoing_tmul, outgoing_tmul, outgoing_tmul,
      h.onBra, h.onBra, Complex.ofReal_add]
    ring
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, mul_add]

/-!

## B. Symmetry and selection

-/

/-- The commutator of scattering with the additive charge has matrix element equal
to the incoming minus outgoing charge times the scattering matrix element. -/
lemma IsDiagonal.matrixElement_sub (h : C.IsDiagonal Q q) (p r s t : V) :
    C.matrixElement (S * totalCharge Q - totalCharge Q * S) p r s t =
      ((q p + q r - (q s + q t) : ℝ) : ℂ) * C.matrixElement S p r s t := by
  simp only [matrixElement, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    h.totalCharge_incoming, h.outgoing_totalCharge, map_smul, smul_eq_mul,
    Complex.ofReal_sub, sub_mul]

variable [AddCommGroup V] {S}

/-- A diagonal additive generator that commutes with the scattering operator enforces
charge selection on scattering amplitudes. -/
lemma respectsCharge_of_commute (h : C.IsDiagonal Q q) (hc : Commute S (totalCharge Q))
    (K : TwoToTwoKinematics V) : K.RespectsCharge (C.amplitude S K) q := by
  rw [RespectsCharge, chargeDefect, amplitude, ← h.matrixElement_sub, hc.eq, sub_self]
  simp [matrixElement]

/-- A diagonal additive charge commuting with scattering is allowed on every
kinematic family. -/
lemma mem_allowedCharges_of_commute (h : C.IsDiagonal Q q) (hc : Commute S (totalCharge Q))
    {X : Type*} (k : X → TwoToTwoKinematics V) : q ∈ allowedCharges k (C.amplitude S ∘ k) :=
  fun x => respectsCharge_of_commute h hc (k x)

/-- When incoming pairs span and outgoing bras separate states, momentum-conserving
scattering commutes with a diagonal additive charge exactly when selection holds. -/
lemma commute_iff (h : C.IsDiagonal Q q)
    (hin : Submodule.span ℂ (Set.range fun pr : V × V => C.incoming pr.1 pr.2) = ⊤)
    (hout : ∀ w, (∀ s t, C.outgoing s t w = 0) → w = 0)
    (hm : ∀ p r s t, p + r ≠ s + t → C.matrixElement S p r s t = 0) :
    Commute S (totalCharge Q) ↔
      ∀ K : TwoToTwoKinematics V, K.RespectsCharge (C.amplitude S K) q := by
  refine ⟨respectsCharge_of_commute h, fun hs => ?_⟩
  suffices S * totalCharge Q - totalCharge Q * S = 0 from sub_eq_zero.mp this
  apply LinearMap.ext_on hin
  rintro _ ⟨⟨p, r⟩, rfl⟩
  rw [LinearMap.zero_apply]
  apply hout
  intro s t
  refine (h.matrixElement_sub S p r s t).trans ?_
  by_cases he : p + r = s + t
  · simpa [RespectsCharge, chargeDefect, amplitude_ofIncomingOutgoing] using
      hs (ofIncomingOutgoing p r s t he)
  rw [hm p r s t he, mul_zero]

/-- A nonzero momentum-redistributing transition excludes an additive generator
commuting with scattering for at least one squared momentum projection. -/
lemma exists_squared_not_commute [Module ℝ V] {K : TwoToTwoKinematics V}
    (ha : C.amplitude S K ≠ 0) (hk : ¬ K.IsMomentumPermutation)
    (G : (V →ₗ[ℝ] ℝ) → Module.End ℂ H)
    (hg : ∀ f, C.IsDiagonal (G f) (fun p => f p ^ 2)) :
    ∃ f, ¬ Commute S (totalCharge (G f)) := by
  by_contra! hc
  apply hk
  exact K.forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation.mp fun f =>
    (K.respectsCharge_iff_of_ne_zero ha _).mp (respectsCharge_of_commute (hg f) (hc f) K)

/-- For a continuous kinematic family with continuous momentum projections and a densely
nonzero amplitude, momentum redistribution even at an amplitude zero rules out simultaneous
conservation of all additive squared momentum projections. -/
lemma exists_squared_not_commute_of_dense [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {X : Type*} [TopologicalSpace X]
    {k : X → TwoToTwoKinematics V} (hk : Continuous k)
    (ha : Dense {x | C.amplitude S (k x) ≠ 0}) (hf : ∀ f : V →ₗ[ℝ] ℝ, Continuous f)
    {x : X} (hx : ¬ (k x).IsMomentumPermutation)
    (G : (V →ₗ[ℝ] ℝ) → Module.End ℂ H)
    (hg : ∀ f, C.IsDiagonal (G f) (fun p => f p ^ 2)) :
    ∃ f, ¬ Commute S (totalCharge (G f)) := by
  obtain ⟨f, h⟩ := exists_squared_notMem_allowedCharges_of_dense k (C.amplitude S ∘ k)
    hk ha hf hx
  exact ⟨f, fun hc => h (mem_allowedCharges_of_commute (hg f) hc k)⟩

end PairChannel
