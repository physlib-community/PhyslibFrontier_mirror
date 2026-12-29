/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.ChronologicalFutureOfSet.FutureHorismos.Basic
/-!

# Future trapped sets

## i. Overview

A future trapped set is defined by causal relations and compactness, without any curvature
condition. This differs from a trapped surface, whose definition involves its mean curvature.
In the Penrose argument, null focusing under an assumption of completeness is what connects
the two notions.

A future trapped set is compact. In a Hausdorff spacetime with timelike-last push-up,
its future horismos is also future trapped.
This form of push-up lets a massive observer replace a causal leg followed by a timelike
leg with a timelike journey between the same endpoints.

## ii. Key results

- `LorentzianMetric.TimeOrientation.IsFutureTrappedSet.isCompact` : a future trapped set is
  compact.
- `LorentzianMetric.TimeOrientation.IsFutureTrappedSet.futureHorismos` : trapping of the
  horismos under timelike-last push-up.

## iii. Table of contents

- A. Future trapped sets and their horismos

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 3.3, discussion of equation (3.10),
  <https://arxiv.org/pdf/2206.05939#page=15>. [ref: steinbauer2022singularity]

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

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {A : Set M}

/-!

## A. Future trapped sets and their horismos

-/

/-- A closed achronal set with compact future horismos. Nonemptiness is a separate
hypothesis when using a trapped set to infer incompleteness. -/
structure IsFutureTrappedSet (A : Set M) : Prop where
  /-- The set contains its limit points. -/
  isClosed : IsClosed A
  /-- No piecewise future-directed timelike curve joins events of the set. -/
  isAchronal : T.IsAchronal A
  /-- The future horismos is compact. -/
  isCompact_futureHorismos : IsCompact (T.futureHorismos A)

variable {T}

/-- A future trapped set is compact. -/
lemma IsFutureTrappedSet.isCompact (h : T.IsFutureTrappedSet A) : IsCompact A :=
  h.isCompact_futureHorismos.of_isClosed_subset h.isClosed h.isAchronal.subset_futureHorismos

/-- In a Hausdorff spacetime with timelike-last push-up, the future horismos of a
future trapped set is itself future trapped. -/
lemma IsFutureTrappedSet.futureHorismos [T2Space M] (h : T.IsFutureTrappedSet A)
    (hpush : T.HasCausalTimelikePushUp) : T.IsFutureTrappedSet (T.futureHorismos A) := by
  refine ⟨h.isCompact_futureHorismos.isClosed, isAchronal_futureHorismos hpush A, ?_⟩
  rw [futureHorismos_futureHorismos_of_isAchronal hpush h.isAchronal]
  exact h.isCompact_futureHorismos

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
