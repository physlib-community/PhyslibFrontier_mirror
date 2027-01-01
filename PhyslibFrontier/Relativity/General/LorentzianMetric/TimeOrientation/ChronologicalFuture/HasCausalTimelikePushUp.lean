/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.IsAchronal
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.Minkowski
/-!

# Push-up with the timelike leg last

## i. Overview

We assume that a causal journey with a timelike leg last can be replaced by a timelike
journey between the same events. This is a hypothesis on the spacetime.

## ii. Key results

- `LorentzianMetric.TimeOrientation.HasCausalTimelikePushUp` : timelike-last push-up.
- `LorentzianMetric.TimeOrientation.hasCausalTimelikePushUp_iff_interior_causalFuture` :
  a criterion for push-up on spacetimes without boundary.
- `LorentzianMetric.TimeOrientation.minkowski_hasCausalTimelikePushUp` : timelike-last push-up
  holds in flat spacetime.

## iii. Table of contents

- A. Timelike-last push-up
- B. Topology of causal futures
- C. Topological criteria for timelike-last push-up
- D. Timelike encounters with the boundary of a causal future
- E. Push-up in flat spacetime

## iv. References

* B. O'Neill, Semi-Riemannian Geometry, Chapter 10, Proposition 46.
  <https://doi.org/10.1016/S0079-8169(08)60045-8>. [ref: oneill1983semi]
* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 3.3, discussion of equation (3.10),
  <https://arxiv.org/pdf/2206.05939#page=15>. [ref: steinbauer2022singularity]

-/
@[expose] public section


open Set Lorentz Lorentz.Vector
open scoped Manifold ContDiff Topology

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation)

/-!

## A. Timelike-last push-up

-/

/-- A causal journey followed by a timelike one has timelike-related endpoints. -/
def HasCausalTimelikePushUp : Prop :=
  ∀ ⦃x y z⦄, y ∈ T.causalFuture x → z ∈ T.chronologicalFuture y → z ∈ T.chronologicalFuture x

/-!

## B. Topology of causal futures

-/

variable {T} [I.Boundaryless]

/-- With timelike-last push-up massive observers can approach every event reachable
by a causal signal from the same source. -/
lemma HasCausalTimelikePushUp.causalFutureOfSet_subset_closure_chronologicalFutureOfSet
    (h : T.HasCausalTimelikePushUp) (A : Set M) :
    T.causalFutureOfSet A ⊆ closure (T.chronologicalFutureOfSet A) := by
  intro q hq
  obtain ⟨p, hp, hpq⟩ := mem_causalFutureOfSet_iff.mp hq
  exact closure_mono (fun _ hr ↦ mem_chronologicalFutureOfSet_iff.mpr
    ⟨p, hp, h hpq hr⟩) (T.self_mem_closure_chronologicalFuture q)

/-- With timelike-last push-up the causal and chronological futures have the same closure. -/
lemma HasCausalTimelikePushUp.closure_causalFutureOfSet (h : T.HasCausalTimelikePushUp)
    (A : Set M) : closure (T.causalFutureOfSet A) = closure (T.chronologicalFutureOfSet A) :=
  Subset.antisymm (closure_minimal
    (h.causalFutureOfSet_subset_closure_chronologicalFutureOfSet A) isClosed_closure)
    (closure_mono (T.chronologicalFutureOfSet_subset_causalFutureOfSet A))

/-- With timelike-last push-up the chronological future is the interior of the causal future. -/
lemma HasCausalTimelikePushUp.interior_causalFutureOfSet (h : T.HasCausalTimelikePushUp)
    (A : Set M) : interior (T.causalFutureOfSet A) = T.chronologicalFutureOfSet A := by
  refine Subset.antisymm ?_ (T.chronologicalFutureOfSet_subset_interior_causalFutureOfSet A)
  exact (interior_mono (h.causalFutureOfSet_subset_closure_chronologicalFutureOfSet A)).trans
    (T.interior_closure_chronologicalFutureOfSet A).le

/-- With timelike-last push-up the causal and chronological futures have the same boundary. -/
lemma HasCausalTimelikePushUp.frontier_causalFutureOfSet (h : T.HasCausalTimelikePushUp)
    (A : Set M) : frontier (T.causalFutureOfSet A) = frontier (T.chronologicalFutureOfSet A) := by
  rw [frontier, frontier, h.closure_causalFutureOfSet, h.interior_causalFutureOfSet,
    (T.isOpen_chronologicalFutureOfSet A).interior_eq]

lemma HasCausalTimelikePushUp.interior_causalFuture (h : T.HasCausalTimelikePushUp)
    (p : M) : interior (T.causalFuture p) = T.chronologicalFuture p := by
  simpa using h.interior_causalFutureOfSet {p}

lemma HasCausalTimelikePushUp.closure_causalFuture (h : T.HasCausalTimelikePushUp)
    (p : M) : closure (T.causalFuture p) = closure (T.chronologicalFuture p) := by
  simpa using h.closure_causalFutureOfSet {p}

lemma HasCausalTimelikePushUp.frontier_causalFuture (h : T.HasCausalTimelikePushUp)
    (p : M) : frontier (T.causalFuture p) = frontier (T.chronologicalFuture p) := by
  simpa using h.frontier_causalFutureOfSet {p}

/-!

## C. Topological criteria for timelike-last push-up

-/

/-- Timelike-last push-up holds exactly when every event's chronological future fills
the interior of its causal future. -/
lemma hasCausalTimelikePushUp_iff_interior_causalFuture :
    T.HasCausalTimelikePushUp ↔ ∀ p, interior (T.causalFuture p) = T.chronologicalFuture p := by
  refine ⟨fun h ↦ h.interior_causalFuture, fun h p q r hpq hqr ↦ ?_⟩
  rw [← h p]
  exact interior_maximal (fun _ hs ↦ mem_causalFuture_trans hpq
    (T.chronologicalFuture_subset_causalFuture q hs)) (T.isOpen_chronologicalFuture q) hqr

/-- Timelike-last push-up holds exactly when each event's causal and chronological futures
have the same closure. -/
lemma hasCausalTimelikePushUp_iff_closure_causalFuture :
    T.HasCausalTimelikePushUp ↔ ∀ p, closure (T.causalFuture p) =
      closure (T.chronologicalFuture p) := by
  refine ⟨fun h ↦ h.closure_causalFuture, fun h p q r hpq hqr ↦ ?_⟩
  have hq : q ∈ closure (T.chronologicalFuture p) := h p ▸ subset_closure hpq
  obtain ⟨s, hsr, hps⟩ := mem_closure_iff.mp hq _ (T.isOpen_chronologicalPast r)
    (mem_chronologicalPast_iff.mpr hqr)
  exact mem_chronologicalFuture_trans hps (mem_chronologicalPast_iff.mp hsr)

/-!

## D. Timelike encounters with the boundary of a causal future

-/

/-- With timelike-last push-up the boundary of the causal future is achronal. -/
lemma HasCausalTimelikePushUp.isAchronal_frontier_causalFutureOfSet
    (h : T.HasCausalTimelikePushUp) (A : Set M) :
    T.IsAchronal (frontier (T.causalFutureOfSet A)) := by
  rw [h.frontier_causalFutureOfSet]
  exact T.isAchronal_frontier_chronologicalFutureOfSet A

variable {A : Set M}

/-- With timelike-last push-up every timelike curve entering the causal future from
outside its closure meets the boundary exactly once. -/
lemma HasCausalTimelikePushUp.existsUnique_mem_frontier_causalFutureOfSet
    (h : T.HasCausalTimelikePushUp) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : T.IsFutureDirectedTimelikeCurveOn γ (Icc a b))
    (ha : γ a ∉ closure (T.causalFutureOfSet A)) (hb : γ b ∈ T.causalFutureOfSet A) :
    ∃! t, t ∈ Icc a b ∧ γ t ∈ frontier (T.causalFutureOfSet A) := by
  have hc : Continuous ((Icc a b).domRestrict γ) :=
    continuousOn_iff_continuous_domRestrict.mp hγ.contMDiffOn.continuousOn
  have hn : (frontier ((Icc a b).domRestrict γ ⁻¹' T.causalFutureOfSet A)).Nonempty := by
    let : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    apply nonempty_frontier_iff.mpr
    refine ⟨⟨⟨b, right_mem_Icc.mpr hab⟩, hb⟩, fun he ↦ ha (subset_closure ?_)⟩
    exact (Set.eq_univ_iff_forall.mp he) ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨⟨t, ht⟩, hmem⟩ := hn.mono (hc.frontier_preimage_subset _)
  exact ⟨t, ⟨ht, hmem⟩, fun s hs ↦
    (h.isAchronal_frontier_causalFutureOfSet A).subsingleton_preimage_inter
      hγ ordConnected_Icc ⟨hs.2, hs.1⟩ ⟨hmem, ht⟩⟩

/-!

## E. Push-up in flat spacetime

-/

/-- In flat spacetime a signal followed by a journey of an observer can be replaced by a journey
of an observer. -/
lemma minkowski_hasCausalTimelikePushUp (d : ℕ) (n : WithTop ℕ∞) :
    (minkowski d n).HasCausalTimelikePushUp := by
  intro p q r hpq hqr
  rw [minkowski_causalFuture] at hpq
  rw [minkowski_chronologicalFuture] at hqr ⊢
  exact mem_interiorFutureLightCone_of_causallyFollows_of_mem hpq hqr

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
