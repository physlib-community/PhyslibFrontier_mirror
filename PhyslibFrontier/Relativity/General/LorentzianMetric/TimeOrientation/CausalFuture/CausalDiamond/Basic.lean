/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.Basic
/-!

# Causal diamonds

## i. Overview

A signal from one event to another can pass through precisely the events in their causal
diamond. Compactness of these regions is one of the conditions for global hyperbolicity.

## ii. Key results

- `LorentzianMetric.TimeOrientation.causalDiamond` : the intersection of a causal future
  with a causal past.
- `LorentzianMetric.TimeOrientation.causalDiamond_subset` : moving the endpoints inward
  shrinks the diamond.

## iii. Table of contents

- A. Causal diamonds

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

## A. Causal diamonds

-/

/-- The causal diamond between two events is the region a signal can traverse on its way
from the first event to the second. -/
noncomputable def causalDiamond (p q : M) : Set M := T.causalFuture p ∩ T.causalPast q

variable {T}

lemma mem_causalDiamond_iff : r ∈ T.causalDiamond p q ↔
    r ∈ T.causalFuture p ∧ q ∈ T.causalFuture r :=
  and_congr_right' mem_causalPast_iff

/-- A causal diamond is nonempty exactly when its endpoints are causally related in order. -/
lemma causalDiamond_nonempty_iff : (T.causalDiamond p q).Nonempty ↔ q ∈ T.causalFuture p := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hpx, hxq⟩ := mem_causalDiamond_iff.mp hx
    exact mem_causalFuture_trans hpx hxq
  · exact fun h ↦ ⟨q, h, T.self_mem_causalPast q⟩

/-- Advancing the initial event and moving the final event into its past shrinks a causal
diamond. -/
lemma causalDiamond_subset {s : M} (hpr : r ∈ T.causalFuture p) (hsq : s ∈ T.causalPast q) :
    T.causalDiamond r s ⊆ T.causalDiamond p q :=
  fun _ hx ↦ ⟨mem_causalFuture_trans hpr hx.1, mem_causalPast_trans hx.2 hsq⟩

/-- Reversing time exchanges the endpoints of a causal diamond. -/
lemma causalDiamond_neg (T : g.TimeOrientation) (p q : M) :
    (-T).causalDiamond p q = T.causalDiamond q p := by
  ext x
  rw [mem_causalDiamond_iff, and_comm]
  exact and_congr mem_causalPast_iff Iff.rfl

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
