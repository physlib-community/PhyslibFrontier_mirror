/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.Basic
/-!

# Chronological futures of sets

## i. Overview

Massive observers departing from a set trace out its chronological future. This open region
is unchanged if observers may also depart from limit points of the set.

## ii. Key results

- `LorentzianMetric.TimeOrientation.mem_chronologicalFutureOfSet_iff` : reachability from
  an event in the set.

## iii. Table of contents

- A. Chronological futures of sets

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 3.3, equation (3.10), <https://arxiv.org/pdf/2206.05939#page=15>.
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

variable {g : LorentzianMetric I n M} {T : g.TimeOrientation} {p q : M}

/-!

## A. Chronological futures of sets

-/

variable (T) in
/-- The chronological future of a set consists of events in the chronological future of at least
one of its members. -/
def chronologicalFutureOfSet (A : Set M) : Set M :=
  ⋃ p ∈ A, T.chronologicalFuture p

lemma mem_chronologicalFutureOfSet_iff {A : Set M} :
    q ∈ T.chronologicalFutureOfSet A ↔ ∃ p ∈ A, q ∈ T.chronologicalFuture p :=
  by simp [chronologicalFutureOfSet]

variable (T) in
@[simp]
lemma chronologicalFutureOfSet_singleton (p : M) :
    T.chronologicalFutureOfSet {p} = T.chronologicalFuture p := by
  ext q
  simp [mem_chronologicalFutureOfSet_iff]

variable {A : Set M}

variable (T) in
/-- The chronological future of any set of events is open. -/
lemma isOpen_chronologicalFutureOfSet (A : Set M) :
    IsOpen (T.chronologicalFutureOfSet A) :=
  isOpen_biUnion fun p _ ↦ T.isOpen_chronologicalFuture p

/-- Any event reachable by timelike travel from a point in the closure is also reachable
by timelike travel from some point in the original set. -/
lemma mem_chronologicalFutureOfSet_of_mem_closure_of_mem_chronologicalFuture (hp : p ∈ closure A)
    (hpq : q ∈ T.chronologicalFuture p) : q ∈ T.chronologicalFutureOfSet A := by
  obtain ⟨x, hx, hxA⟩ := mem_closure_iff.mp hp _ (T.isOpen_chronologicalPast q)
    (mem_chronologicalPast_iff.mpr hpq)
  exact mem_chronologicalFutureOfSet_iff.mpr ⟨x, hxA, mem_chronologicalPast_iff.mp hx⟩

variable (T) in
@[simp]
lemma chronologicalFutureOfSet_closure (A : Set M) :
    T.chronologicalFutureOfSet (closure A) = T.chronologicalFutureOfSet A := by
  ext q
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := mem_chronologicalFutureOfSet_iff.mp h
    exact mem_chronologicalFutureOfSet_of_mem_closure_of_mem_chronologicalFuture hp hpq
  · intro h
    obtain ⟨p, hp, hpq⟩ := mem_chronologicalFutureOfSet_iff.mp h
    exact mem_chronologicalFutureOfSet_iff.mpr ⟨p, subset_closure hp, hpq⟩

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
