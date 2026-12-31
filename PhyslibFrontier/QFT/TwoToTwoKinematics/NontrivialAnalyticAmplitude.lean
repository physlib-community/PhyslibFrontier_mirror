/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.NontrivialAnalyticAmplitude
public import PhyslibFrontier.QFT.TwoToTwoKinematics.AllowedCharges
/-!

# Selection rules for analytic scattering amplitudes

## i. Overview

On a connected open region of real scattering parameters, one nonzero value of a
real analytic amplitude suffices to constrain continuous charges throughout the region.
If projected momentum transfers are also analytic, conservation of a single squared
projection requires one fixed projected transfer to vanish throughout the region.

## ii. Key results

- `NontrivialAnalyticAmplitude.squared_mem_allowedCharges_iff` :
  the projected transfer criterion.

## iii. Table of contents

- A. Conservation up to the boundary
- B. Fixed momentum transfers

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

open Filter Topology Set

open TwoToTwoKinematics

namespace NontrivialAnalyticAmplitude

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Set X} {A : X → ℂ} (hA : NontrivialAnalyticAmplitude U A)

include hA

/-!

## A. Conservation up to the boundary

-/

variable {V : Type*} [AddCommGroup V] {k : X → TwoToTwoKinematics V}

section

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- Continuous allowed charges are conserved even at zeros of a nontrivial analytic
amplitude for continuously varying momenta. -/
lemma chargeDefect_eq_zero (hk : ContinuousOn k U) {q : V → ℝ} (hq : Continuous q)
    (h : q ∈ allowedCharges (U.domRestrict k) (U.domRestrict A)) {x : X} (hx : x ∈ U) :
    (k x).chargeDefect q = 0 :=
  chargeDefect_eq_zero_of_dense _ _ (continuousOn_iff_continuous_domRestrict.mp hk)
    hA.dense_ne_zero hq h ⟨x, hx⟩

/-- For a nontrivial analytic amplitude a continuous allowed charge is conserved at
limiting configurations when the momenta extend continuously. -/
lemma chargeDefect_eq_zero_on_closure (hk : ContinuousOn k (closure U))
    {q : V → ℝ} (hq : Continuous q) (h : q ∈ allowedCharges (U.domRestrict k) (U.domRestrict A))
    {x : X} (hx : x ∈ closure U) : (k x).chargeDefect q = 0 := by
  have he : EqOn (fun y => (k y).chargeDefect q) 0 U :=
    fun _ hy => hA.chargeDefect_eq_zero (hk.mono subset_closure) hq h hy
  exact he.of_subset_closure ((continuous_chargeDefect hq).comp_continuousOn hk)
    continuousOn_const subset_closure (Subset.refl _) hx

/-- For a nontrivial analytic amplitude with momenta continuous up to the boundary,
a continuous charge is allowed exactly when it is conserved throughout the region and
on its boundary. -/
lemma mem_allowedCharges_iff_on_closure (hk : ContinuousOn k (closure U))
    {q : V → ℝ} (hq : Continuous q) :
    q ∈ allowedCharges (U.domRestrict k) (U.domRestrict A) ↔
      ∀ x ∈ closure U, (k x).chargeDefect q = 0 := by
  refine ⟨fun h _ hx => hA.chargeDefect_eq_zero_on_closure hk hq h hx, ?_⟩
  intro h x
  exact mul_eq_zero_of_left (Complex.ofReal_eq_zero.mpr (h x (subset_closure x.property))) _

/-- For a nontrivial analytic amplitude with momenta continuous up to the boundary,
a change in the unordered pair of particle momenta even at a limiting configuration
rules out conservation of the sum of the particles’ momentum outer products. -/
lemma exists_squared_notMem_allowedCharges [Module ℝ V] (hk : ContinuousOn k (closure U))
    (hc : ∀ f : V →ₗ[ℝ] ℝ, Continuous f) {x : X} (hx : x ∈ closure U)
    (hr : ¬ (k x).IsMomentumPermutation) :
    ∃ f : V →ₗ[ℝ] ℝ, (fun p => f p ^ 2) ∉ allowedCharges (U.domRestrict k) (U.domRestrict A) := by
  by_contra! h
  exact hr ((k x).forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation.mp
    fun f => hA.chargeDefect_eq_zero_on_closure hk ((hc f).pow 2) (h f) hx)

end

/-!

## B. Fixed momentum transfers

-/

variable [Module ℝ V]

/-- For a nontrivial analytic amplitude on a connected region with analytic projected
momentum transfers, the square of a particle’s momentum projection is allowed exactly when
the first outgoing particle’s projected momentum matches that of the same incoming particle
throughout the region. -/
lemma squared_mem_allowedCharges_iff (f : V →ₗ[ℝ] ℝ)
    (h₀ : AnalyticOnNhd ℝ (fun x => f ((k x).momentum 0 + (k x).momentum 2)) U)
    (h₁ : AnalyticOnNhd ℝ (fun x => f ((k x).momentum 1 + (k x).momentum 2)) U) :
    (fun p => f p ^ 2) ∈ allowedCharges (U.domRestrict k) (U.domRestrict A) ↔
      (∀ x ∈ U, f ((k x).momentum 0 + (k x).momentum 2) = 0) ∨
      (∀ x ∈ U, f ((k x).momentum 1 + (k x).momentum 2) = 0) := by
  constructor
  · intro h
    by_cases hz : ∀ x ∈ U, f ((k x).momentum 0 + (k x).momentum 2) = 0
    · exact Or.inl hz
    push Not at hz
    obtain ⟨x, hx, hn⟩ := hz
    right
    have hp : ∀ y ∈ U, f ((k y).momentum 0 + (k y).momentum 2) *
          f ((k y).momentum 1 + (k y).momentum 2) = 0 := by
      intro y hy
      have hd : Continuous fun z : U => f ((k z).momentum 0 + (k z).momentum 2) *
          f ((k z).momentum 1 + (k z).momentum 2) :=
        continuousOn_iff_continuous_domRestrict.mp (h₀.continuousOn.mul h₁.continuousOn)
      refine closure_minimal (s := {z : U | A z ≠ 0}) ?_ (isClosed_eq hd continuous_const)
        (hA.dense_ne_zero ⟨y, hy⟩)
      intro z hz
      have hdq := ((k z).respectsCharge_iff_of_ne_zero hz _).mp (h z)
      rw [chargeDefect_squared] at hdq
      exact (mul_eq_zero.mp hdq).resolve_left (by norm_num)
    apply h₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero hA.isPreconnected hx
    filter_upwards [hA.isOpen.mem_nhds hx, (h₀ x hx).continuousAt.eventually_ne hn] with y hy hne
    exact (mul_eq_zero.mp (hp y hy)).resolve_left hne
  · intro h x
    have hd : (k x).chargeDefect (fun p => f p ^ 2) = 0 := by
      rw [chargeDefect_squared]
      rcases h with h | h <;> simp [h x x.property]
    exact mul_eq_zero_of_left (Complex.ofReal_eq_zero.mpr hd) _

/-- For a nontrivial analytic amplitude on a connected region with analytic projected
momentum transfers, the sum of the particles’ momentum outer products is conserved exactly
when one fixed permutation matches the outgoing momenta to the incoming momenta throughout
the region. -/
lemma forall_squared_mem_allowedCharges_iff
    (h₀ : ∀ f : V →ₗ[ℝ] ℝ,
      AnalyticOnNhd ℝ (fun x => f ((k x).momentum 0 + (k x).momentum 2)) U)
    (h₁ : ∀ f : V →ₗ[ℝ] ℝ,
      AnalyticOnNhd ℝ (fun x => f ((k x).momentum 1 + (k x).momentum 2)) U) :
    (∀ f : V →ₗ[ℝ] ℝ, (fun p => f p ^ 2) ∈ allowedCharges (U.domRestrict k) (U.domRestrict A)) ↔
      (∀ x ∈ U, (k x).momentum 0 + (k x).momentum 2 = 0) ∨
      (∀ x ∈ U, (k x).momentum 1 + (k x).momentum 2 = 0) := by
  simp_rw [fun f => hA.squared_mem_allowedCharges_iff f (h₀ f) (h₁ f)]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hx'
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℝ hy'
    have hf₁ := (h f).resolve_left (fun e => hf (e x hx)) y hy
    have hg₀ := (h g).resolve_right (fun e => hg (e y hy)) x hx
    rcases h (f + g) with he | he
    · exact hf (by simpa [hg₀] using he x hx)
    · exact hg (by simpa [hf₁] using he y hy)
  · intro h f
    exact h.imp (fun he x hx => by rw [he x hx, map_zero])
      (fun he x hx => by rw [he x hx, map_zero])

end NontrivialAnalyticAmplitude
