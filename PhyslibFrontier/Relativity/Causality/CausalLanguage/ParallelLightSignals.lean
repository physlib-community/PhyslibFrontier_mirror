/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure
import PhyslibFrontier.Mathematics.ForMathlib.Data.Sum.Basic
/-!

# Parallel light signals in the causal language

## i. Overview

How can two laboratories compare the directions of light signals without a shared frame?
For parallel signals the null hyperplanes of the two light rays either coincide or have no
common event. For different directions the hyperplanes intersect but the second cannot contain
both endpoints of the first signal. This gives a test using only cause and effect.

We give the test as a first-order formula. In Minkowski spacetime with positive spatial
dimension the test selects precisely pairs of nonzero future-directed lightlike displacements
that are scalar multiples of each other. This also gives a way to send a parallel signal from
any chosen event.

## ii. Key results

- `realize_parallelLightSignalsFormula` : the formula tests parallelism by null hyperplane
  incidence in any causal structure.
- `map_parallelLightSignals_iff` : causal isomorphisms preserve parallel light signals.
- `parallelLightSignals_iff_exists_sub_eq_smul_sub` : in positive spatial dimension two light
  signals in Minkowski spacetime are parallel exactly when the displacements are proportional.
- `parallelLightSignals_add_sub` : translating a light signal in Minkowski spacetime gives a
  parallel signal in every positive spatial dimension.

## iii. Table of contents

- A. Testing parallelism by incidence
- B. Parallel signals in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime
open ContinuousLinearMap (map_add₂ map_sub₂ map_smul₂)

/-!

## A. Testing parallelism by incidence

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- Two nontrivial light signals from `p` to `q` and from `r` to `s` are parallel if,
whenever the null hyperplanes of their rays intersect, the second hyperplane contains both
endpoints of the first signal. This tests direction without a choice of coordinates. -/
def ParallelLightSignals (p q r s : M) : Prop :=
  q ∈ futureLightCone p ∧ q ≠ p ∧ s ∈ futureLightCone r ∧ s ≠ r ∧
    ∀ z, z ∈ nullHyperplane p q → z ∈ nullHyperplane r s →
      p ∈ nullHyperplane r s ∧ q ∈ nullHyperplane r s

lemma parallelLightSignals_iff {p q r s : M} :
    ParallelLightSignals p q r s ↔
      q ∈ futureLightCone p ∧ q ≠ p ∧ s ∈ futureLightCone r ∧ s ≠ r ∧
        ∀ z, z ∈ nullHyperplane p q → z ∈ nullHyperplane r s →
          p ∈ nullHyperplane r s ∧ q ∈ nullHyperplane r s := Iff.rfl

/-- The causal formula for parallel light signals, with a bound variable for a common event
of the two null hyperplanes. -/
def parallelLightSignalsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  let lift (i : α ⊕ Fin n) := i.map id Fin.castSucc
  let z : α ⊕ Fin (n + 1) := .inr (Fin.last n)
  let plane := nullHyperplaneFormula (lift r) (lift s)
  futureLightConeFormula p q ⊓ (∼((Term.var q).bdEqual (Term.var p)) ⊓
    (futureLightConeFormula r s ⊓ (∼((Term.var s).bdEqual (Term.var r)) ⊓
      ∀' (nullHyperplaneFormula (lift p) (lift q) z ⟹ plane z ⟹
        (plane (lift p) ⊓ plane (lift q))))))

@[simp]
lemma realize_parallelLightSignalsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (parallelLightSignalsFormula p q r s).Realize v xs ↔
      ParallelLightSignals (Sum.elim v xs p) (Sum.elim v xs q) (Sum.elim v xs r)
        (Sum.elim v xs s) := by
  simp [parallelLightSignalsFormula, parallelLightSignals_iff,
    Sum.elim_map_apply, Fin.snoc_comp_castSucc]

/-- Causal isomorphisms preserve parallel light signals. -/
@[simp]
lemma map_parallelLightSignals_iff (g : M ≃[Language.causal] N) {p q r s : M} :
    ParallelLightSignals (g p) (g q) (g r) (g s) ↔ ParallelLightSignals p q r s := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, r, s])
    (parallelLightSignalsFormula (.inl 0) (.inl 1) (.inl 2) (.inl 3))
  simpa [Formula.Realize] using h

/-!

## B. Parallel signals in Minkowski spacetime

-/

variable {d : ℕ} {p q r s : SpaceTime (d + 1)}

/-- Parallel light signals have orthogonal displacements in Minkowski spacetime. -/
lemma ParallelLightSignals.minkowskiProduct_sub_sub_eq_zero (h : ParallelLightSignals p q r s) :
    ⟪q - p, s - r⟫ₘ = 0 := by
  rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq] at h
  obtain ⟨hp, hq, hr, hs, h⟩ := h
  simp only [SpaceTime.mem_nullHyperplane_iff hp hq, SpaceTime.mem_nullHyperplane_iff hr hs] at h
  by_contra hne
  let t := -⟪p - r, s - r⟫ₘ / ⟪q - p, s - r⟫ₘ
  obtain ⟨ha, hb⟩ := h (t • (q - p) + p) (by
    rw [add_sub_cancel_right, map_smul₂, (mem_futureLightConeBoundary_iff.mp hp).1,
      _root_.smul_zero]) (by
    rw [add_sub_assoc, map_add₂, map_smul₂, smul_eq_mul, div_mul_cancel₀ _ hne, neg_add_cancel])
  apply hne
  rw [← sub_sub_sub_cancel_right q p r, map_sub₂, hb, ha, sub_zero]

/-- The displacement of one parallel light signal is a multiple of the other in Minkowski
spacetime. -/
lemma ParallelLightSignals.exists_sub_eq_smul_sub (h : ParallelLightSignals p q r s) :
    ∃ c : ℝ, s - r = c • (q - p) := by
  have hz := h.minkowskiProduct_sub_sub_eq_zero
  rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq] at h
  obtain ⟨hp, hq, hr, _⟩ := h
  exact (minkowskiProduct_eq_zero_iff_of_lightLike
    ((lightLike_iff_norm_sq_zero _).mpr (mem_futureLightConeBoundary_iff.mp hp).1)
    ((lightLike_iff_norm_sq_zero _).mpr (mem_futureLightConeBoundary_iff.mp hr).1)
    (sub_ne_zero.mpr hq)).mp hz

/-- Two nontrivial light signals in Minkowski spacetime are parallel exactly when their
displacements are scalar multiples of each other. -/
lemma parallelLightSignals_iff_exists_sub_eq_smul_sub
    (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p)
    (hr : s ∈ futureLightConeBoundary r) (hs : s ≠ r) :
    ParallelLightSignals p q r s ↔ ∃ c : ℝ, s - r = c • (q - p) := by
  refine ⟨ParallelLightSignals.exists_sub_eq_smul_sub, ?_⟩
  rintro ⟨c, hc⟩
  rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq]
  refine ⟨hp, hq, hr, hs, ?_⟩
  simp only [SpaceTime.mem_nullHyperplane_iff hp hq, SpaceTime.mem_nullHyperplane_iff hr hs]
  intro z hz hz'
  have ha : ⟪p - r, s - r⟫ₘ = 0 := by
    rw [← sub_sub_sub_cancel_left r p z, map_sub₂, hz', hc, map_smul, hz,
      _root_.smul_zero, sub_zero]
  refine ⟨ha, ?_⟩
  rw [← sub_add_sub_cancel q p r, map_add₂, ha, hc, map_smul,
    (mem_futureLightConeBoundary_iff.mp hp).1, _root_.smul_zero, add_zero]

/-- A translated nontrivial light signal is parallel to the original in Minkowski spacetime. -/
lemma parallelLightSignals_add_sub (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p)
    (r : SpaceTime (d + 1)) : ParallelLightSignals p q r (r + (q - p)) := by
  have hr : r + (q - p) ∈ futureLightConeBoundary r := by
    rwa [mem_futureLightConeBoundary_iff, add_sub_cancel_left, ← mem_futureLightConeBoundary_iff]
  have hs : r + (q - p) ≠ r := by simpa using sub_ne_zero.mpr hq
  exact (parallelLightSignals_iff_exists_sub_eq_smul_sub hp hq hr hs).mpr ⟨1, by simp⟩

end FirstOrder.Language.causal
