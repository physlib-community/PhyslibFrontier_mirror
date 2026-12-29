/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.Basic
/-!

# Causal futures of sets

## i. Overview

Signals from any event of a set trace out its causal future. This includes the set itself.

## ii. Key results

- `LorentzianMetric.TimeOrientation.mem_causalFutureOfSet_iff` : reachability from
  an event in the set.

## iii. Table of contents

- A. Causal futures of sets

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

## A. Causal futures of sets

-/

variable (T) in
/-- The causal future of a set consists of events in the causal future of at least
one of its members. -/
def causalFutureOfSet (A : Set M) : Set M :=
  ⋃ p ∈ A, T.causalFuture p

lemma mem_causalFutureOfSet_iff {A : Set M} :
    q ∈ T.causalFutureOfSet A ↔ ∃ p ∈ A, q ∈ T.causalFuture p :=
  by simp [causalFutureOfSet]

variable (T) in
@[simp]
lemma causalFutureOfSet_singleton (p : M) :
    T.causalFutureOfSet {p} = T.causalFuture p := by
  ext q
  simp [mem_causalFutureOfSet_iff]

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
