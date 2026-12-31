/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Convex.KreinMilman
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.KMSState

/-!
# Extremal KMS states

## i. Overview

At fixed inverse temperature, a system can have several equilibrium states. An extremal
KMS state represents a single phase. It cannot be prepared by mixing two distinct
KMS states at that temperature. This differs from purity, where the two states need
not be in equilibrium.

We compare states through their expectation values. In this space the equilibrium states
form a compact convex set. The Krein–Milman theorem gives approximation by finite mixtures
of extremal KMS states in the weak-star topology, not necessarily in norm.

In an extremal phase, central observables have no fluctuations. This concerns the center
of the original C⋆-algebra, not the potentially larger center of the von Neumann algebra
generated in the state’s representation.

## ii. Key results

* `CStarDynamicalSystem.isExtremeKMSState_iff` characterizes extremality by mixtures.
* `CStarDynamicalSystem.closure_convexHull_isExtremeKMSState` gives the weak-star
  approximation of equilibrium states by mixtures of phases.
* `CStarDynamicalSystem.IsExtremeKMSState.extend_mul_of_central` gives factorization
  of correlations with central operators.
* `CStarDynamicalSystem.IsExtremeKMSState.gnsStarAlgHom_eq_smul_of_central` gives
  the action of central operators in an extremal phase.

## iii. Table of contents

- A. Extremality and mixtures
- B. Existence and approximation
- C. Selection by expectation values
- D. Factorization in an extremal phase
- E. Commutative systems
- F. Central operators in extremal phases

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2,
  2nd ed., [§5.3, Theorem 5.3.30](https://doi.org/10.1007/978-3-662-03444-6_3)
  (structure of the set of KMS states). [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory Set

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  (τ : CStarDynamicalSystem 𝒜) (β : ℝ)

/-! ## A. Extremality and mixtures -/

/-- An extremal equilibrium state for the evolution `τ` at inverse temperature `β` is
an extreme point of the set of KMS states at that inverse temperature. -/
def IsExtremeKMSState (ω : (ofCStarAlgebra 𝒜).State) : Prop :=
  State.expectation 𝒜 ω ∈ (State.expectation 𝒜 '' {ρ | τ.IsKMSState β ρ}).extremePoints ℝ

variable {τ β} {ω : (ofCStarAlgebra 𝒜).State}

/-- Every extremal equilibrium state satisfies the KMS condition. -/
lemma IsExtremeKMSState.isKMSState (h : τ.IsExtremeKMSState β ω) : τ.IsKMSState β ω := by
  obtain ⟨ρ, hρ, he⟩ := h.1
  exact State.expectation_injective 𝒜 he ▸ hρ

/-- An equilibrium state is extremal exactly when it cannot be written as a mixture with
positive weights of two distinct equilibrium states at its own inverse temperature. -/
lemma isExtremeKMSState_iff : τ.IsExtremeKMSState β ω ↔ τ.IsKMSState β ω ∧
    ∀ ρ σ, τ.IsKMSState β ρ → τ.IsKMSState β σ → ∀ t : unitInterval,
      0 < (t : ℝ) → (t : ℝ) < 1 → Channel.mix ρ σ t = ω → ρ = ω ∧ σ = ω := by
  constructor
  · intro h
    refine ⟨h.isKMSState, ?_⟩
    intro ρ σ hρ hσ t ht ht' he
    have hm := (mem_extremePoints.mp h).2 _ ⟨ρ, hρ, rfl⟩ _ ⟨σ, hσ, rfl⟩
    rw [openSegment_symm, openSegment_eq_image] at hm
    have he' := State.expectation_mix 𝒜 ρ σ t
    rw [he, add_comm] at he'
    obtain ⟨ha, hb⟩ := hm ⟨t, ⟨ht, ht'⟩, he'.symm⟩
    exact ⟨State.expectation_injective 𝒜 ha, State.expectation_injective 𝒜 hb⟩
  · rintro ⟨hω, h⟩
    refine mem_extremePoints.mpr ⟨⟨ω, hω, rfl⟩, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨σ, hσ, rfl⟩ hm
    rw [openSegment_symm, openSegment_eq_image] at hm
    obtain ⟨t, ht, he⟩ := hm
    obtain ⟨rfl, rfl⟩ := h ρ σ hρ hσ ⟨t, ht.1.le, ht.2.le⟩ ht.1 ht.2
      (State.expectation_injective 𝒜 (by rw [State.expectation_mix, add_comm]; exact he))
    exact ⟨rfl, rfl⟩

/-- A unique equilibrium state is extremal. -/
lemma IsKMSState.isExtremeKMSState_of_unique (h : τ.IsKMSState β ω)
    (hu : ∀ ρ, τ.IsKMSState β ρ → ρ = ω) : τ.IsExtremeKMSState β ω :=
  isExtremeKMSState_iff.mpr ⟨h, fun ρ σ hρ hσ _ _ _ _ => ⟨hu ρ hρ, hu σ hσ⟩⟩

/-! ## B. Existence and approximation -/

variable (τ β)

lemma expectation_image_isExtremeKMSState :
    State.expectation 𝒜 '' {ω | τ.IsExtremeKMSState β ω} =
      (State.expectation 𝒜 '' {ω | τ.IsKMSState β ω}).extremePoints ℝ := by
  ext φ
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact hω
  · intro h
    obtain ⟨ω, _, rfl⟩ := h.1
    exact ⟨ω, h, rfl⟩

/-- Every equilibrium state can be approximated in the weak-star topology by finite mixtures
of extremal equilibrium states at the same inverse temperature. -/
lemma closure_convexHull_isExtremeKMSState :
    closure (convexHull ℝ (State.expectation 𝒜 '' {ω | τ.IsExtremeKMSState β ω})) =
      State.expectation 𝒜 '' {ω | τ.IsKMSState β ω} := by
  rw [expectation_image_isExtremeKMSState]
  exact closure_convexHull_extremePoints (τ.isCompact_isKMSState β)
    (τ.convex_expectation_isKMSState β)

/-- Any weak-star closed convex constraint satisfied by all extremal phases holds in every
KMS state at the same inverse temperature. -/
lemma expectation_mem_of_isExtremeKMSState {s : Set (𝒜 → ℂ)} (hc : IsClosed s)
    (hv : Convex ℝ s) (h : ∀ ρ, τ.IsExtremeKMSState β ρ → State.expectation 𝒜 ρ ∈ s)
    (hω : τ.IsKMSState β ω) : State.expectation 𝒜 ω ∈ s := by
  have hs : State.expectation 𝒜 '' {ρ | τ.IsExtremeKMSState β ρ} ⊆ s := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact h ρ hρ
  have ht := closure_minimal (convexHull_min hs hv) hc
  rw [closure_convexHull_isExtremeKMSState] at ht
  exact ht ⟨ω, hω, rfl⟩

variable {τ β}

/-- If all extremal phases at a fixed inverse temperature coincide with a given state,
every equilibrium state at that inverse temperature coincides with it. -/
lemma IsKMSState.eq_of_forall_isExtremeKMSState (hω : τ.IsKMSState β ω)
    {σ : (ofCStarAlgebra 𝒜).State} (h : ∀ ρ, τ.IsExtremeKMSState β ρ → ρ = σ) : ω = σ := by
  apply State.expectation_injective 𝒜
  exact τ.expectation_mem_of_isExtremeKMSState β (isClosed_singleton (x := State.expectation 𝒜 σ))
    (convex_singleton _) (fun ρ hρ => congrArg _ (h ρ hρ)) hω

/-- Whenever equilibrium exists, there is an extremal equilibrium state. -/
lemma IsKMSState.exists_isExtremeKMSState (hω : τ.IsKMSState β ω) :
    ∃ ρ, τ.IsExtremeKMSState β ρ := by
  have h := (τ.isCompact_isKMSState β).extremePoints_nonempty ⟨_, ω, hω, rfl⟩
  rw [← expectation_image_isExtremeKMSState, image_nonempty] at h
  exact h

/-- Coexistence of distinct equilibrium states implies coexistence of distinct extremal phases. -/
lemma IsKMSState.exists_ne_isExtremeKMSState (hω : τ.IsKMSState β ω)
    {σ : (ofCStarAlgebra 𝒜).State} (hσ : τ.IsKMSState β σ) (hne : ω ≠ σ) :
    ∃ ρ ψ, τ.IsExtremeKMSState β ρ ∧ τ.IsExtremeKMSState β ψ ∧ ρ ≠ ψ := by
  obtain ⟨ρ, hρ⟩ := hω.exists_isExtremeKMSState
  by_contra! h
  have he : ∀ ψ, τ.IsExtremeKMSState β ψ → ψ = ρ := fun ψ hψ => h ψ ρ hψ hρ
  exact hne ((hω.eq_of_forall_isExtremeKMSState he).trans
    (hσ.eq_of_forall_isExtremeKMSState he).symm)

/-! ## C. Selection by expectation values -/

/-- At any fixed inverse temperature admitting equilibrium, each continuous real linear
functional of equilibrium expectations attains its maximum in an extremal phase. -/
lemma IsKMSState.exists_isExtremeKMSState_max (hω : τ.IsKMSState β ω)
    (l : (𝒜 → ℂ) →L[ℝ] ℝ) :
    ∃ ρ, τ.IsExtremeKMSState β ρ ∧ ∀ σ, τ.IsKMSState β σ →
      l (State.expectation 𝒜 σ) ≤ l (State.expectation 𝒜 ρ) := by
  let s := State.expectation 𝒜 '' {ρ | τ.IsKMSState β ρ}
  have hc : IsCompact s := τ.isCompact_isKMSState β
  have he : IsExposed ℝ s {y ∈ s | ∀ z ∈ s, l z ≤ l y} := fun _ => ⟨l, rfl⟩
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨_, ω, hω, rfl⟩ l.continuous.continuousOn
  obtain ⟨y, hy⟩ := (he.isCompact hc).extremePoints_nonempty ⟨x, hx, hm⟩
  obtain ⟨ρ, _, rfl⟩ := hy.1.1
  exact ⟨ρ, he.isExtreme.extremePoints_subset_extremePoints hy,
    fun σ hσ => hy.1.2 _ ⟨σ, hσ, rfl⟩⟩

/-- At any fixed inverse temperature admitting equilibrium, an extremal phase
maximizes the real part of an operator's equilibrium expectation. -/
lemma IsKMSState.exists_isExtremeKMSState_max_re (hω : τ.IsKMSState β ω) (A : 𝒜) :
    ∃ ρ, τ.IsExtremeKMSState β ρ ∧ ∀ σ, τ.IsKMSState β σ →
      (σ.extend A).re ≤ (ρ.extend A).re :=
  hω.exists_isExtremeKMSState_max (Complex.reCLM.comp (ContinuousLinearMap.proj A))

/-- At any fixed inverse temperature admitting equilibrium, an extremal phase
minimizes the real part of an operator's equilibrium expectation. -/
lemma IsKMSState.exists_isExtremeKMSState_min_re (hω : τ.IsKMSState β ω) (A : 𝒜) :
    ∃ ρ, τ.IsExtremeKMSState β ρ ∧ ∀ σ, τ.IsKMSState β σ →
      (ρ.extend A).re ≤ (σ.extend A).re := by
  simpa using hω.exists_isExtremeKMSState_max_re (-A)

/-- At any fixed inverse temperature admitting equilibrium, the real parts of an
operator's equilibrium expectations fill a closed interval with both endpoints attained
in extremal phases. -/
lemma IsKMSState.exists_isExtremeKMSState_Icc (hω : τ.IsKMSState β ω) (A : 𝒜) :
    ∃ ρ σ, τ.IsExtremeKMSState β ρ ∧ τ.IsExtremeKMSState β σ ∧
      {x : ℝ | ∃ ψ, τ.IsKMSState β ψ ∧ (ψ.extend A).re = x} =
        Icc (ρ.extend A).re (σ.extend A).re := by
  obtain ⟨ρ, hρ, hl⟩ := hω.exists_isExtremeKMSState_min_re A
  obtain ⟨σ, hσ, hu⟩ := hω.exists_isExtremeKMSState_max_re A
  refine ⟨ρ, σ, hρ, hσ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨hl ψ hψ, hu ψ hψ⟩
  · let l : (𝒜 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj A)
    have hv := (τ.convex_expectation_isKMSState β).linear_image l.toLinearMap
    have hs := hv.ordConnected.out
      (show l (State.expectation 𝒜 ρ) ∈ _ from ⟨_, ⟨ρ, hρ.isKMSState, rfl⟩, rfl⟩)
      (show l (State.expectation 𝒜 σ) ∈ _ from ⟨_, ⟨σ, hσ.isKMSState, rfl⟩, rfl⟩)
    intro x hx
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, he⟩ := hs hx
    exact ⟨ψ, hψ, he⟩

/-! ## D. Factorization in an extremal phase -/

/-- In an extremal KMS state a central observable of zero mean has vanishing
correlation with every operator. -/
lemma IsExtremeKMSState.extend_mul_eq_zero_of_central_of_extend_eq_zero
    (h : τ.IsExtremeKMSState β ω)
    {X : 𝒜} (hx : IsSelfAdjoint X) (hc : ∀ A, Commute X A) (hz : ω.extend X = 0)
    (A : 𝒜) : ω.extend (X * A) = 0 := by
  let r : ℝ := (‖X‖ + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hn : ‖r • X‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ (by positivity : 0 < ‖X‖ + 1)]
    simp
  obtain ⟨ρ, σ, hρ, hσ, hm, he, _⟩ := h.isKMSState.exists_mix_of_central
    ((show IsSelfAdjoint r from star_trivial r).smul hx) (fun B => (hc B).smul_left r)
    (by rw [← Complex.coe_smul, map_smul, hz, smul_zero]) hn
  obtain ⟨rfl, _⟩ := (isExtremeKMSState_iff.mp h).2 ρ σ hρ hσ _
    (by norm_num) (by norm_num) hm
  have he' := he A
  rw [smul_mul_assoc, ← Complex.coe_smul, map_smul] at he'
  exact (smul_eq_zero.mp (add_left_cancel (he'.symm.trans (add_zero _).symm))).resolve_left
    (Complex.ofReal_ne_zero.mpr hr.ne')

/-- In an extremal KMS state the correlation of a central observable with any operator
is the product of their expectations. -/
lemma IsExtremeKMSState.extend_mul_of_central_selfAdjoint (h : τ.IsExtremeKMSState β ω)
    (X : selfAdjoint 𝒜) (hc : ∀ A, Commute (X : 𝒜) A) (A : 𝒜) :
    ω.extend ((X : 𝒜) * A) = ω.extend X * ω.extend A := by
  have hc' (B : 𝒜) : Commute (ω.centered X : 𝒜) B := by
    rw [State.coe_centered]
    exact (hc B).sub_left ((Commute.one_left B).smul_left _)
  have he := h.extend_mul_eq_zero_of_central_of_extend_eq_zero (ω.centered X).property hc'
    (by rw [State.extend_apply, State.apply_centered, Complex.ofReal_zero]) A
  rw [State.coe_centered, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul] at he
  rw [State.extend_apply]
  exact sub_eq_zero.mp he

/-- Central observables have zero variance in an extremal KMS state. -/
lemma IsExtremeKMSState.variance_eq_zero_of_central (h : τ.IsExtremeKMSState β ω)
    (X : selfAdjoint 𝒜) (hc : ∀ A, Commute (X : 𝒜) A) : ω.variance X = 0 := by
  apply Complex.ofReal_injective
  rw [State.variance_eq_sub, State.moment_one, Complex.ofReal_sub, State.coe_moment,
    pow_two, h.extend_mul_of_central_selfAdjoint X hc, State.extend_apply]
  simp [sq]

/-- Correlations with any central operator factorize in an extremal KMS state. -/
lemma IsExtremeKMSState.extend_mul_of_central (h : τ.IsExtremeKMSState β ω)
    {C : 𝒜} (hc : ∀ A, Commute C A) (A : 𝒜) :
    ω.extend (C * A) = ω.extend C * ω.extend A := by
  have hs (B : 𝒜) : Commute (star C) B := (hc (star B)).star_left
  have hr := h.extend_mul_of_central_selfAdjoint (realPart C) (fun B => by
    rw [realPart_apply_coe]
    exact ((hc B).add_left (hs B)).smul_left _) A
  have hi := h.extend_mul_of_central_selfAdjoint (imaginaryPart C) (fun B => by
    rw [imaginaryPart_apply_coe]
    exact (((hc B).sub_left (hs B)).smul_left _).smul_left _) A
  rw [← realPart_add_I_smul_imaginaryPart C, add_mul, smul_mul_assoc, map_add, map_smul,
    hr, hi, map_add, map_smul, add_mul, smul_mul_assoc]

/-- A central projection has probability zero or one in an extremal KMS state. -/
lemma IsExtremeKMSState.extend_eq_zero_or_one_of_central_of_isIdempotentElem
    (h : τ.IsExtremeKMSState β ω)
    {P : 𝒜} (hc : ∀ A, Commute P A) (hp : IsIdempotentElem P) :
    ω.extend P = 0 ∨ ω.extend P = 1 := by
  have he := h.extend_mul_of_central hc P
  rw [hp.eq] at he
  exact or_iff_not_imp_left.mpr fun hn => mul_left_cancel₀ hn (by rw [mul_one]; exact he.symm)

/-! ## E. Commutative systems -/

/-- A multiplicative equilibrium state is extremal at its inverse temperature. -/
lemma IsKMSState.isExtremeKMSState_of_mul (h : τ.IsKMSState β ω)
    (hm : ∀ A B, ω.extend (A * B) = ω.extend A * ω.extend B) :
    τ.IsExtremeKMSState β ω := by
  refine isExtremeKMSState_iff.mpr ⟨h, ?_⟩
  intro ρ σ _ _ t ht ht' he
  exact State.eq_of_mix_eq_of_mul hm ht ht' he

/-- In a commutative system an equilibrium state is extremal exactly when it is
multiplicative. -/
lemma IsKMSState.isExtremeKMSState_iff_mul (h : τ.IsKMSState β ω)
    (hc : ∀ A B : 𝒜, Commute A B) :
    τ.IsExtremeKMSState β ω ↔ ∀ A B, ω.extend (A * B) = ω.extend A * ω.extend B :=
  ⟨fun he A => he.extend_mul_of_central (hc A), h.isExtremeKMSState_of_mul⟩

/-! ## F. Central operators in extremal phases -/

variable {A : 𝒜}

/-- In the GNS representation of an extremal KMS state, every operator in the center
of the original C⋆-algebra acts by its expectation value. -/
lemma IsExtremeKMSState.gnsStarAlgHom_eq_smul_of_central (h : τ.IsExtremeKMSState β ω)
    (hc : ∀ B, Commute A B) : ω.extend.gnsStarAlgHom A = ω.extend A • 1 := by
  rw [← map_one ω.extend.gnsStarAlgHom, ← map_smul, h.isKMSState.gnsStarAlgHom_eq_iff]
  intro B
  rw [h.extend_mul_of_central hc, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

/-- For a commutative system a KMS state is extremal at its inverse temperature
exactly when every operator acts by its expectation value in the state’s GNS representation. -/
lemma IsKMSState.isExtremeKMSState_iff_gnsStarAlgHom_eq_smul (h : τ.IsKMSState β ω)
    (hc : ∀ A B : 𝒜, Commute A B) :
    τ.IsExtremeKMSState β ω ↔ ∀ A, ω.extend.gnsStarAlgHom A = ω.extend A • 1 := by
  refine ⟨fun he A => he.gnsStarAlgHom_eq_smul_of_central (hc A), fun he => ?_⟩
  apply h.isExtremeKMSState_of_mul
  intro A B
  have ha := he A
  rw [← map_one ω.extend.gnsStarAlgHom, ← map_smul, h.gnsStarAlgHom_eq_iff] at ha
  rw [ha, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

end CStarDynamicalSystem
