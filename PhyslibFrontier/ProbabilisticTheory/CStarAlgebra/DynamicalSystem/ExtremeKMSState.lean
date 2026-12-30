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

## ii. Key results

* `CStarDynamicalSystem.isExtremeKMSState_iff` characterizes extremality by mixtures.
* `CStarDynamicalSystem.closure_convexHull_isExtremeKMSState` gives the weak-star
  approximation of equilibrium states by mixtures of phases.

## iii. Table of contents

- A. Extremality and mixtures
- B. Existence and approximation
- C. Selection by expectation values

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

end CStarDynamicalSystem
