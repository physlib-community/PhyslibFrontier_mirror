/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.CausalDiamond.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.CausalFutureOfSet
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.Basic
/-!

# Causal diamonds between sets

## i. Overview

Allow the emitter and receiver of a signal to range over two sets. We study the
resulting causal diamond and cover it by finitely many causal diamonds between pairs
of events when the endpoint sets are compact.

## ii. Key results

- `LorentzianMetric.TimeOrientation.causalDiamondOfSets` : the region between two sets.
## iii. Table of contents

- A. Diamonds between sets
- B. Finite covers

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2, [page 8](https://arxiv.org/pdf/2206.05939#page=8).
  [ref: steinbauer2022singularity]

-/
@[expose] public section

open Set

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {p q r : M}

/-!

## A. Diamonds between sets

-/

/-- The region a signal can traverse from a source set to a receiver set. -/
noncomputable def causalDiamondOfSets (A B : Set M) : Set M :=
  T.causalFutureOfSet A ∩ (-T).causalFutureOfSet B

variable {T} {A B C D : Set M}

lemma mem_causalDiamondOfSets_iff : r ∈ T.causalDiamondOfSets A B ↔
    ∃ p ∈ A, ∃ q ∈ B, r ∈ T.causalDiamond p q := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨p, hp, hpr⟩ := mem_causalFutureOfSet_iff.mp ha
    obtain ⟨q, hq, hqr⟩ := mem_causalFutureOfSet_iff.mp hb
    exact ⟨p, hp, q, hq, hpr, hqr⟩
  · rintro ⟨p, hp, q, hq, hr⟩
    exact ⟨mem_causalFutureOfSet_iff.mpr ⟨p, hp, hr.1⟩,
      mem_causalFutureOfSet_iff.mpr ⟨q, hq, hr.2⟩⟩

@[simp]
lemma causalDiamondOfSets_singleton (T : g.TimeOrientation) (p q : M) :
    T.causalDiamondOfSets {p} {q} = T.causalDiamond p q := by
  ext x
  simp [mem_causalDiamondOfSets_iff]

lemma causalDiamondOfSets_neg (T : g.TimeOrientation) (A B : Set M) :
    (-T).causalDiamondOfSets A B = T.causalDiamondOfSets B A := by
  rw [causalDiamondOfSets, neg_neg, inter_comm, causalDiamondOfSets]

lemma causalDiamondOfSets_mono (ha : A ⊆ C) (hb : B ⊆ D) :
    T.causalDiamondOfSets A B ⊆ T.causalDiamondOfSets C D := by
  intro x hx
  obtain ⟨p, hp, q, hq, hx⟩ := mem_causalDiamondOfSets_iff.mp hx
  exact mem_causalDiamondOfSets_iff.mpr ⟨p, ha hp, q, hb hq, hx⟩

/-- Every signal between events in a causal diamond between two sets stays
inside the diamond. -/
lemma causalDiamond_subset_causalDiamondOfSets (hp : p ∈ T.causalDiamondOfSets A B)
    (hq : q ∈ T.causalDiamondOfSets A B) : T.causalDiamond p q ⊆ T.causalDiamondOfSets A B := by
  obtain ⟨a, ha, hap⟩ := mem_causalFutureOfSet_iff.mp hp.1
  obtain ⟨b, hb, hbq⟩ := mem_causalFutureOfSet_iff.mp hq.2
  exact fun _ hx ↦ mem_causalDiamondOfSets_iff.mpr
    ⟨a, ha, b, hb, causalDiamond_subset hap hbq hx⟩

/-- Every region lies in the diamond from itself to itself. -/
lemma subset_causalDiamondOfSets_self (T : g.TimeOrientation) (A : Set M) :
    A ⊆ T.causalDiamondOfSets A A := by
  intro x hx
  exact mem_causalDiamondOfSets_iff.mpr
    ⟨x, hx, x, hx, T.self_mem_causalFuture x, T.self_mem_causalPast x⟩

/-- The diamond from a set to itself is its smallest causally convex superset. -/
lemma causalDiamondOfSets_self_subset_iff
    (hconv : ∀ p ∈ B, ∀ q ∈ B, T.causalDiamond p q ⊆ B) :
    T.causalDiamondOfSets A A ⊆ B ↔ A ⊆ B := by
  refine ⟨(T.subset_causalDiamondOfSets_self A).trans, fun hab x hx ↦ ?_⟩
  obtain ⟨p, hp, q, hq, hx⟩ := mem_causalDiamondOfSets_iff.mp hx
  exact hconv p (hab hp) q (hab hq) hx

/-- Taking the causal convex hull of a diamond leaves it unchanged. -/
@[simp]
lemma causalDiamondOfSets_idempotent (T : g.TimeOrientation) (A B : Set M) :
    T.causalDiamondOfSets (T.causalDiamondOfSets A B) (T.causalDiamondOfSets A B) =
      T.causalDiamondOfSets A B :=
  Subset.antisymm ((causalDiamondOfSets_self_subset_iff fun _ hp _ hq ↦
    causalDiamond_subset_causalDiamondOfSets hp hq).mpr Subset.rfl)
    (T.subset_causalDiamondOfSets_self _)

/-!

## B. Finite covers

-/

variable [I.Boundaryless]

/-- A diamond between compact sets fits inside a finite union of causal
diamonds between pairs of events. -/
lemma exists_finset_causalDiamond_cover (T : g.TimeOrientation) (hA : IsCompact A)
    (hB : IsCompact B) : ∃ s t : Finset M,
    T.causalDiamondOfSets A B ⊆ ⋃ p ∈ s, ⋃ q ∈ t, T.causalDiamond p q := by
  obtain ⟨s, hs⟩ := T.exists_finset_chronologicalFuture_cover hA
  obtain ⟨t, ht⟩ := (-T).exists_finset_chronologicalFuture_cover hB
  refine ⟨s, t, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hx⟩ := mem_causalDiamondOfSets_iff.mp hx
  obtain ⟨p, hp, hpa⟩ := mem_iUnion₂.mp (hs ha)
  obtain ⟨q, hq, hqb⟩ := mem_iUnion₂.mp (ht hb)
  exact mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨q, hq,
    causalDiamond_subset (T.chronologicalFuture_subset_causalFuture p hpa)
      (T.chronologicalPast_subset_causalPast q hqb) hx⟩⟩

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
