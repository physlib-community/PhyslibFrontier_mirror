/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.ChronologicalFutureOfSet.Basic
/-!

# Achronal sets

## i. Overview

An observer with mass can visit an achronal set at most once. Light may still travel between
its events. The Penrose theorem assumes a closed future-trapped surface. Its proof uses a
distinct notion, a future trapped set, which must be achronal.

The openness of the chronological past lets us move the starting event of a timelike journey
slightly while keeping its destination fixed. Thus taking the closure of a set adds nothing to
its chronological future. This also explains why the boundary of a chronological future is
achronal.

## ii. Key results

- `LorentzianMetric.TimeOrientation.IsAchronal` : no piecewise future-directed timelike
  curve joins events in the set.
- `LorentzianMetric.TimeOrientation.IsAchronal.closure` : achronality survives taking limits.
- `LorentzianMetric.TimeOrientation.isAchronal_frontier_chronologicalFutureOfSet` : the
  boundary of a chronological future is achronal.

## iii. Table of contents

- A. Achronal sets and timelike curves
- B. Achronality and closure
- C. Achronal boundaries

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 3.3 (achronality), <https://arxiv.org/pdf/2206.05939#page=15>,
  and Section 3.5 (future sets), <https://arxiv.org/pdf/2206.05939#page=17>.
  [ref: steinbauer2022singularity]

-/
@[expose] public section

open Set

open scoped Manifold ContDiff Topology

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {A B : Set M} {p q : M}

/-!

## A. Achronal sets and timelike curves

-/

/-- A set is achronal if no piecewise future-directed timelike curve starts and ends in it,
even at the same event. -/
def IsAchronal (A : Set M) : Prop :=
  ∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → q ∉ T.chronologicalFuture p

variable {T}

lemma IsAchronal.mono (h : T.IsAchronal B) (hAB : A ⊆ B) : T.IsAchronal A :=
  fun _ hp _ hq ↦ h (hAB hp) (hAB hq)

/-- Reversing time preserves achronality. -/
lemma IsAchronal.neg (h : T.IsAchronal A) : (-T).IsAchronal A :=
  fun _ hp _ hq hpq ↦ h hq hp (mem_chronologicalPast_iff.mp hpq)

@[simp]
lemma isAchronal_neg_iff : (-T).IsAchronal A ↔ T.IsAchronal A :=
  ⟨fun h ↦ by simpa using h.neg, IsAchronal.neg⟩

@[simp]
lemma isAchronal_singleton_iff : T.IsAchronal {p} ↔ p ∉ T.chronologicalFuture p := by
  simp [IsAchronal]

/-- A future-directed timelike curve on an interval meets an achronal set at most once. -/
lemma IsAchronal.subsingleton_preimage_inter (h : T.IsAchronal A) {γ : ℝ → M} {s : Set ℝ}
    (hγ : T.IsFutureDirectedTimelikeCurveOn γ s) (hs : s.OrdConnected) :
    (γ ⁻¹' A ∩ s).Subsingleton := by
  rintro a ⟨ha, has⟩ b ⟨hb, hbs⟩
  exact le_antisymm
    (le_of_not_gt fun hba ↦ h hb ha (hγ.apply_mem_chronologicalFuture hs hbs has hba))
    (le_of_not_gt fun hab ↦ h ha hb (hγ.apply_mem_chronologicalFuture hs has hbs hab))

/-!

## B. Achronality and closure

-/

lemma isAchronal_iff_disjoint_chronologicalFutureOfSet :
    T.IsAchronal A ↔ Disjoint A (T.chronologicalFutureOfSet A) := by
  rw [Set.disjoint_left]
  constructor
  · intro h q hq hmem
    obtain ⟨p, hp, hpq⟩ := mem_chronologicalFutureOfSet_iff.mp hmem
    exact h hp hq hpq
  · exact fun h p hp _ hq hpq ↦ h hq (mem_chronologicalFutureOfSet_iff.mpr ⟨p, hp, hpq⟩)

/-- The closure of an achronal set is achronal. -/
lemma IsAchronal.closure (h : T.IsAchronal A) : T.IsAchronal (closure A) := by
  rw [isAchronal_iff_disjoint_chronologicalFutureOfSet, chronologicalFutureOfSet_closure]
  exact (isAchronal_iff_disjoint_chronologicalFutureOfSet.mp h).closure_left
    (T.isOpen_chronologicalFutureOfSet A)

/-!

## C. Achronal boundaries

-/

/-- The boundary of a set containing its own chronological future is achronal. -/
lemma isAchronal_frontier_of_chronologicalFutureOfSet_subset
    (h : T.chronologicalFutureOfSet A ⊆ A) : T.IsAchronal (frontier A) := by
  intro p hp q hq hpq
  exact hq.2 (interior_maximal h (T.isOpen_chronologicalFutureOfSet A)
    (mem_chronologicalFutureOfSet_of_mem_closure_of_mem_chronologicalFuture hp.1 hpq))

variable (T)

/-- The boundary of the chronological future of a set is achronal. -/
lemma isAchronal_frontier_chronologicalFutureOfSet (A : Set M) :
    T.IsAchronal (frontier (T.chronologicalFutureOfSet A)) := by
  apply isAchronal_frontier_of_chronologicalFutureOfSet_subset
  intro r hr
  obtain ⟨q, hq, hqr⟩ := mem_chronologicalFutureOfSet_iff.mp hr
  obtain ⟨p, hp, hpq⟩ := mem_chronologicalFutureOfSet_iff.mp hq
  exact mem_chronologicalFutureOfSet_iff.mpr ⟨p, hp, mem_chronologicalFuture_trans hpq hqr⟩

/-- The boundary of the chronological future of an event is achronal. -/
lemma isAchronal_frontier_chronologicalFuture (p : M) :
    T.IsAchronal (frontier (T.chronologicalFuture p)) := by
  simpa using T.isAchronal_frontier_chronologicalFutureOfSet {p}

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
