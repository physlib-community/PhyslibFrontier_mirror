/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.CausalDiamond.CausalDiamondOfSets
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.ChronologicalFutureOfSet.FutureHorismos.IsFutureTrappedSet
/-!

# Global hyperbolicity

## i. Overview

Global hyperbolicity rules out two-way signalling between distinct events and requires
compact causal diamonds. We use the causal relation of finite chains of continuously
differentiable curves, rather than locally Lipschitz curves.

In a Hausdorff spacetime without boundary these compactness conditions make the causal
relation closed even when both endpoints vary. In particular the future horismos of a
compact surface is closed. This allows one to prove compactness of the horismos by bounding
it inside a compact family of light rays in the Penrose argument.

## ii. Key results

- `LorentzianMetric.TimeOrientation.IsGloballyHyperbolic` : causality and compact diamonds.
- `LorentzianMetric.TimeOrientation.IsGloballyHyperbolic.isClosed_setOf_mem_causalFuture` :
  closedness of the causal relation.
- `LorentzianMetric.TimeOrientation.IsGloballyHyperbolic.isClosed_futureHorismos` :
  closedness of the future horismos of a compact set.

- `LorentzianMetric.TimeOrientation.IsGloballyHyperbolic.isCompact_causalDiamondOfSets` :
  compactness for compact endpoint sets.
- `IsGloballyHyperbolic.isFutureTrappedSet_iff_exists_finset_chronologicalPast_cover` :
  a finite receiver criterion for trapping.

## iii. Table of contents

- A. Global hyperbolicity
- B. Closedness of the causal relation
- C. Compact sources
- D. Diamonds between compact sets
- E. Bounds on the future horismos
- F. Removing timelike-related source events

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

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {p q : M}

/-!

## A. Global hyperbolicity

-/

/-- A time-oriented spacetime is globally hyperbolic if the causal relation is antisymmetric
and every causal diamond is compact. -/
structure IsGloballyHyperbolic : Prop where
  /-- Distinct events cannot send signals to each other in both directions. -/
  antisymmetric : ∀ ⦃p q : M⦄, q ∈ T.causalFuture p → p ∈ T.causalFuture q → p = q
  /-- Every causal diamond is compact. -/
  isCompact_causalDiamond : ∀ p q, IsCompact (T.causalDiamond p q)

namespace IsGloballyHyperbolic

variable {T} (h : T.IsGloballyHyperbolic)

include h

/-- Global hyperbolicity is invariant under time reversal. -/
lemma neg : (-T).IsGloballyHyperbolic where
  antisymmetric _ _ hp hq :=
    h.antisymmetric (mem_causalPast_iff.mp hq) (mem_causalPast_iff.mp hp)
  isCompact_causalDiamond p q := by
    rw [causalDiamond_neg]
    exact h.isCompact_causalDiamond q p

/-- In a globally hyperbolic spacetime a signal returning to its starting event cannot
visit any other event. -/
lemma causalDiamond_self (p : M) : T.causalDiamond p p = {p} := by
  ext q
  rw [mem_causalDiamond_iff, mem_singleton_iff]
  exact ⟨fun hq ↦ h.antisymmetric hq.2 hq.1, by
    rintro rfl
    exact ⟨T.self_mem_causalFuture _, T.self_mem_causalFuture _⟩⟩

/-- Distinct events in a globally hyperbolic spacetime have different causal futures. -/
lemma causalFuture_injective : Function.Injective T.causalFuture := by
  intro p q heq
  exact h.antisymmetric (causalFuture_subset_causalFuture_iff.mp heq.ge)
    (causalFuture_subset_causalFuture_iff.mp heq.le)

/-!

## B. Closedness of the causal relation

-/

variable [T2Space M] [I.Boundaryless]

/-- The causal future of an event in a globally hyperbolic spacetime is closed. -/
lemma isClosed_causalFuture (p : M) : IsClosed (T.causalFuture p) := by
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  obtain ⟨r, -, hr⟩ := mem_closure_iff.mp (T.self_mem_closure_chronologicalFuture q)
    univ isOpen_univ (mem_univ _)
  suffices q ∈ closure (T.causalDiamond p r) from
    (closure_minimal Subset.rfl (h.isCompact_causalDiamond p r).isClosed this).1
  refine mem_closure_iff.mpr fun U hU hqU ↦ ?_
  obtain ⟨x, ⟨hx, hxr⟩, hpx⟩ := mem_closure_iff.mp hq _
    (hU.inter (T.isOpen_chronologicalPast r)) ⟨hqU, mem_chronologicalPast_iff.mpr hr⟩
  exact ⟨x, hx, hpx, T.chronologicalPast_subset_causalPast r hxr⟩

/-- The causal past of an event in a globally hyperbolic spacetime is closed. -/
lemma isClosed_causalPast (p : M) : IsClosed (T.causalPast p) :=
  h.neg.isClosed_causalFuture p

/-- In a globally hyperbolic spacetime, if a signal can reach an event from every event
in the chronological past of a source,
then it can reach the event from the source itself. -/
lemma mem_causalFuture_iff_forall_mem_chronologicalPast :
    q ∈ T.causalFuture p ↔ ∀ r ∈ T.chronologicalPast p, q ∈ T.causalFuture r := by
  refine ⟨fun hpq r hr ↦ mem_causalFuture_trans
    (mem_causalPast_iff.mp (T.chronologicalPast_subset_causalPast p hr)) hpq, fun hall ↦ ?_⟩
  exact mem_causalPast_iff.mp (closure_minimal (fun r hr ↦ mem_causalPast_iff.mpr (hall r hr))
    (h.isClosed_causalPast q) (T.self_mem_closure_chronologicalPast p))

/-- The causal relation in a globally hyperbolic spacetime is closed under simultaneous
limits of the emission and reception events. -/
lemma isClosed_setOf_mem_causalFuture : IsClosed {z : M × M | z.2 ∈ T.causalFuture z.1} := by
  refine isClosed_of_closure_subset fun z hz ↦
    h.mem_causalFuture_iff_forall_mem_chronologicalPast.mpr fun r hr ↦ ?_
  by_contra hn
  obtain ⟨w, ⟨hw, hnw⟩, hsig⟩ := mem_closure_iff.mp hz _
    ((T.isOpen_chronologicalFuture r).prod (h.isClosed_causalFuture r).isOpen_compl)
    ⟨mem_chronologicalPast_iff.mp hr, hn⟩
  exact hnw (mem_causalFuture_trans (T.chronologicalFuture_subset_causalFuture r hw) hsig)

/-!

## C. Compact sources

-/

/-- The causal future of a compact set in a globally hyperbolic spacetime is closed. -/
lemma isClosed_causalFutureOfSet {A : Set M} (hA : IsCompact A) :
    IsClosed (T.causalFutureOfSet A) := by
  let := isCompact_iff_compactSpace.mp hA
  have heq : T.causalFutureOfSet A = Prod.snd ''
      {z : A × M | z.2 ∈ T.causalFuture z.1.val} := by
    ext q
    rw [mem_causalFutureOfSet_iff]
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨(⟨p, hp⟩, q), hpq, rfl⟩
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact ⟨p, p.property, hpq⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (h.isClosed_setOf_mem_causalFuture.preimage
    (show Continuous (fun z : A × M ↦ (z.1.val, z.2)) by fun_prop))

/-- The future horismos of a compact set in a globally hyperbolic spacetime is closed. -/
lemma isClosed_futureHorismos {A : Set M} (hA : IsCompact A) : IsClosed (T.futureHorismos A) :=
  (h.isClosed_causalFutureOfSet hA).sdiff (T.isOpen_chronologicalFutureOfSet A)

/-- Under causal-timelike push-up the causal future of a compact source in a globally
hyperbolic spacetime is the closure of its chronological future. -/
lemma causalFutureOfSet_eq_closure_chronologicalFutureOfSet (hpush : T.HasCausalTimelikePushUp)
    {A : Set M} (hA : IsCompact A) :
    T.causalFutureOfSet A = closure (T.chronologicalFutureOfSet A) := by
  rw [← hpush.closure_causalFutureOfSet, (h.isClosed_causalFutureOfSet hA).closure_eq]

/-- Under timelike-last push-up the future horismos of a compact source in a globally
hyperbolic spacetime is the boundary of its causal future. -/
lemma futureHorismos_eq_frontier_causalFutureOfSet (hpush : T.HasCausalTimelikePushUp)
    {A : Set M} (hA : IsCompact A) :
    T.futureHorismos A = frontier (T.causalFutureOfSet A) :=
  (hpush.futureHorismos_eq_frontier_causalFutureOfSet_iff A).mpr (h.isClosed_causalFutureOfSet hA)

/-- Under causal-timelike push-up the future horismos of a compact source in a globally
hyperbolic spacetime is the boundary of its chronological future. -/
lemma futureHorismos_eq_frontier_chronologicalFutureOfSet (hpush : T.HasCausalTimelikePushUp)
    {A : Set M} (hA : IsCompact A) :
    T.futureHorismos A = frontier (T.chronologicalFutureOfSet A) := by
  rw [h.futureHorismos_eq_frontier_causalFutureOfSet hpush hA, hpush.frontier_causalFutureOfSet]

/-- In a globally hyperbolic spacetime with timelike-last push-up a compact achronal set
is future trapped exactly when its causal future has compact boundary. -/
lemma isFutureTrappedSet_iff_isCompact_frontier_causalFutureOfSet
    (hpush : T.HasCausalTimelikePushUp) {A : Set M} (hA : IsCompact A) (hach : T.IsAchronal A) :
    T.IsFutureTrappedSet A ↔ IsCompact (frontier (T.causalFutureOfSet A)) := by
  rw [← h.futureHorismos_eq_frontier_causalFutureOfSet hpush hA]
  exact ⟨fun ht ↦ ht.isCompact_futureHorismos, fun hc ↦ ⟨hA.isClosed, hach, hc⟩⟩

/-- In a globally hyperbolic spacetime with timelike-last push-up a timelike observer
entering the causal future of a compact source meets the source's future horismos
exactly once. -/
lemma existsUnique_mem_futureHorismos (hpush : T.HasCausalTimelikePushUp)
    {A : Set M} (hA : IsCompact A) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : T.IsFutureDirectedTimelikeCurveOn γ (Set.Icc a b))
    (ha : γ a ∉ T.causalFutureOfSet A) (hb : γ b ∈ T.causalFutureOfSet A) :
    ∃! t, t ∈ Set.Icc a b ∧ γ t ∈ T.futureHorismos A := by
  rw [h.futureHorismos_eq_frontier_causalFutureOfSet hpush hA]
  apply hpush.existsUnique_mem_frontier_causalFutureOfSet hab hγ _ hb
  rwa [(h.isClosed_causalFutureOfSet hA).closure_eq]

/-- In a globally hyperbolic spacetime a compact achronal set is future trapped if its
future horismos lies in a compact region. -/
lemma isFutureTrappedSet_of_futureHorismos_subset {A K : Set M} (hA : IsCompact A)
    (hach : T.IsAchronal A) (hK : IsCompact K) (hsub : T.futureHorismos A ⊆ K) :
    T.IsFutureTrappedSet A :=
  ⟨hA.isClosed, hach, hK.of_isClosed_subset (h.isClosed_futureHorismos hA) hsub⟩

/-!

## D. Diamonds between compact sets

-/

variable {A B : Set M}

/-- In a globally hyperbolic spacetime the diamond between compact sets is compact. -/
lemma isCompact_causalDiamondOfSets (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (T.causalDiamondOfSets A B) := by
  obtain ⟨s, t, hsub⟩ := T.exists_finset_causalDiamond_cover hA hB
  exact (s.isCompact_biUnion fun p _ ↦ t.isCompact_biUnion fun q _ ↦
    h.isCompact_causalDiamond p q).of_isClosed_subset
      ((h.isClosed_causalFutureOfSet hA).inter (h.neg.isClosed_causalFutureOfSet hB)) hsub

/-- In a globally hyperbolic spacetime every compact region has a compact causally convex
neighbourhood bounded by finite sets of emitters and receivers. -/
lemma exists_isCompact_causalDiamondOfSets_with_subset_interior (hA : IsCompact A) :
    ∃ s t : Finset M, IsCompact (T.causalDiamondOfSets s t) ∧
      A ⊆ interior (T.causalDiamondOfSets s t) := by
  obtain ⟨s, hs⟩ := T.exists_finset_chronologicalFuture_cover hA
  obtain ⟨t, ht⟩ := (-T).exists_finset_chronologicalFuture_cover hA
  refine ⟨s, t, h.isCompact_causalDiamondOfSets s.finite_toSet.isCompact t.finite_toSet.isCompact,
    fun x hx ↦ ?_⟩
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.mp (ht hx)
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (((T.isOpen_chronologicalFuture p).inter
    (T.isOpen_chronologicalPast q)).mem_nhds ⟨hpx, hqx⟩) fun y hy ↦ ?_
  exact mem_causalDiamondOfSets_iff.mpr ⟨p, hp, q, hq,
    T.chronologicalFuture_subset_causalFuture p hy.1,
    T.chronologicalPast_subset_causalPast q hy.2⟩

/-!

## E. Bounds on the future horismos

-/

/-- In a globally hyperbolic spacetime a compact achronal set is future trapped if its
future horismos lies in the causal past of a compact set. -/
lemma isFutureTrappedSet_of_futureHorismos_subset_causalPast (hA : IsCompact A)
    (hach : T.IsAchronal A) (hB : IsCompact B)
    (hsub : T.futureHorismos A ⊆ (-T).causalFutureOfSet B) : T.IsFutureTrappedSet A :=
  h.isFutureTrappedSet_of_futureHorismos_subset hA hach (h.isCompact_causalDiamondOfSets hA hB)
    fun _ hx ↦ ⟨hx.1, hsub hx⟩

/-- In a globally hyperbolic spacetime a compact achronal set is future trapped exactly
when finitely many receivers can collect timelike signals from its entire future horismos. -/
lemma isFutureTrappedSet_iff_exists_finset_chronologicalPast_cover
    (hA : IsCompact A) (hach : T.IsAchronal A) :
    T.IsFutureTrappedSet A ↔
      ∃ t : Finset M, T.futureHorismos A ⊆ ⋃ q ∈ t, T.chronologicalPast q := by
  constructor
  · exact fun ht ↦ (-T).exists_finset_chronologicalFuture_cover ht.isCompact_futureHorismos
  · rintro ⟨t, ht⟩
    apply h.isFutureTrappedSet_of_futureHorismos_subset_causalPast hA hach t.finite_toSet.isCompact
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_causalFutureOfSet_iff.mpr ⟨q, hq, T.chronologicalPast_subset_causalPast q hxq⟩

/-!

## F. Removing timelike-related source events

-/

omit [T2Space M] in
/-- Global hyperbolicity excludes closed timelike curves. -/
lemma self_notMem_chronologicalFuture (p : M) : p ∉ T.chronologicalFuture p := by
  intro hp
  obtain ⟨q, hq, hf, hn⟩ := mem_closure_iff.mp
    (T.self_mem_closure_chronologicalFuture_sdiff_singleton p) _
    (T.isOpen_chronologicalPast p) (mem_chronologicalPast_iff.mpr hp)
  exact hn (h.antisymmetric (T.chronologicalFuture_subset_causalFuture _
    (mem_chronologicalPast_iff.mp hq)) (T.chronologicalFuture_subset_causalFuture _ hf))

omit [T2Space M] in
/-- Every nonempty compact source in a globally hyperbolic spacetime has an event
outside the chronological future of the source. -/
lemma nonempty_inter_futureHorismos (hA : IsCompact A) (ha : A.Nonempty) :
    (A ∩ T.futureHorismos A).Nonempty := by
  by_contra hn
  have hc : A ⊆ ⋃ p : A, T.chronologicalFuture p := by
    intro q hq
    by_contra hq'
    exact hn ⟨q, hq, mem_futureHorismos_iff.mpr ⟨⟨q, hq, T.self_mem_causalFuture _⟩,
      fun p hp hpq => hq' (mem_iUnion.mpr ⟨⟨p, hp⟩, hpq⟩)⟩⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover
    (fun p : A => T.chronologicalFuture p) (fun p => T.isOpen_chronologicalFuture p) hc
  have cover (q : M) (hq : q ∈ A) : ∃ p : A, p ∈ s ∧ q ∈ T.chronologicalFuture p := by
    obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.mp (hs hq)
    exact ⟨p, hp, hpq⟩
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy, -⟩ := cover x hx
  obtain ⟨p, hp⟩ := s.exists_maximalFor (fun p : A => T.chronologicalFuture p) ⟨y, hy⟩
  obtain ⟨q, hq, hqp⟩ := cover p p.property
  have he : T.chronologicalFuture q ⊆ T.chronologicalFuture p :=
    hp.2 hq (fun _ hr => mem_chronologicalFuture_trans hqp hr)
  exact h.self_notMem_chronologicalFuture p (he hqp)

/-- Each event in the causal future of a compact source receives a signal from
an event of the source on its future horismos in a globally hyperbolic spacetime. -/
lemma exists_mem_inter_futureHorismos_of_mem_causalFutureOfSet (hA : IsCompact A)
    (hq : q ∈ T.causalFutureOfSet A) :
    ∃ p ∈ A ∩ T.futureHorismos A, q ∈ T.causalFuture p := by
  obtain ⟨x, hx, hxq⟩ := mem_causalFutureOfSet_iff.mp hq
  obtain ⟨p, ⟨hp, hpq⟩, he⟩ := h.nonempty_inter_futureHorismos
    (hA.inter_right (h.isClosed_causalPast q)) ⟨x, hx, mem_causalPast_iff.mpr hxq⟩
  refine ⟨p, ⟨hp, mem_futureHorismos_iff.mpr ⟨⟨p, hp, T.self_mem_causalFuture _⟩, ?_⟩⟩,
    mem_causalPast_iff.mp hpq⟩
  intro y hy hyp
  exact (mem_futureHorismos_iff.mp he).2 y ⟨hy, mem_causalPast_iff.mpr
    (mem_causalFuture_trans (T.chronologicalFuture_subset_causalFuture _ hyp)
      (mem_causalPast_iff.mp hpq))⟩ hyp

/-- In a globally hyperbolic spacetime the part of a compact source on its future
horismos generates the entire causal future of the source. -/
lemma causalFutureOfSet_inter_futureHorismos (hA : IsCompact A) :
    T.causalFutureOfSet (A ∩ T.futureHorismos A) = T.causalFutureOfSet A := by
  ext q
  rw [mem_causalFutureOfSet_iff]
  refine ⟨?_, h.exists_mem_inter_futureHorismos_of_mem_causalFutureOfSet hA⟩
  rintro ⟨p, hp, hpq⟩
  exact mem_causalFutureOfSet_iff.mpr ⟨p, hp.1, hpq⟩

/-- Under global hyperbolicity and causal-timelike push-up the part of a compact
source on its future horismos generates the entire chronological future of the source. -/
lemma chronologicalFutureOfSet_inter_futureHorismos (hpush : T.HasCausalTimelikePushUp)
    (hA : IsCompact A) :
    T.chronologicalFutureOfSet (A ∩ T.futureHorismos A) = T.chronologicalFutureOfSet A := by
  ext q
  rw [mem_chronologicalFutureOfSet_iff, mem_chronologicalFutureOfSet_iff]
  constructor
  · rintro ⟨p, hp, hpq⟩
    exact ⟨p, hp.1, hpq⟩
  rintro ⟨p, hp, hpq⟩
  obtain ⟨x, hx, hxp⟩ := h.exists_mem_inter_futureHorismos_of_mem_causalFutureOfSet hA
    (mem_causalFutureOfSet_iff.mpr ⟨p, hp, T.self_mem_causalFuture _⟩)
  exact ⟨x, hx, hpush hxp hpq⟩

/-- Under global hyperbolicity and causal-timelike push-up restricting a compact
source to its future horismos preserves the future horismos. -/
lemma futureHorismos_inter_futureHorismos (hpush : T.HasCausalTimelikePushUp)
    (hA : IsCompact A) : T.futureHorismos (A ∩ T.futureHorismos A) = T.futureHorismos A :=
  congrArg₂ (· \ ·)
    (h.causalFutureOfSet_inter_futureHorismos hA)
    (h.chronologicalFutureOfSet_inter_futureHorismos hpush hA)

/-- Under global hyperbolicity and causal-timelike push-up the future horismos of a
compact source is its own future horismos. -/
lemma futureHorismos_futureHorismos (hpush : T.HasCausalTimelikePushUp) (hA : IsCompact A) :
    T.futureHorismos (T.futureHorismos A) = T.futureHorismos A := by
  have he := futureHorismos_futureHorismos_of_isAchronal hpush
    (T.isAchronal_inter_futureHorismos A)
  rwa [h.futureHorismos_inter_futureHorismos hpush hA] at he

/-- Under global hyperbolicity and causal-timelike push-up removing the events of a
compact source in its chronological future preserves the part of the horismos off the source. -/
lemma futureHorismos_sdiff_inter_futureHorismos (hpush : T.HasCausalTimelikePushUp)
    (hA : IsCompact A) :
    T.futureHorismos (A ∩ T.futureHorismos A) \ (A ∩ T.futureHorismos A) =
      T.futureHorismos A \ A := by
  rw [h.futureHorismos_inter_futureHorismos hpush hA]
  exact Set.ext fun _ => ⟨fun hx => ⟨hx.1, fun ha => hx.2 ⟨ha, hx.1⟩⟩,
    fun hx => ⟨hx.1, fun ha => hx.2 ha.1⟩⟩

/-- Under global hyperbolicity and causal-timelike push-up the part of a compact
source on its future horismos is future trapped exactly when that horismos is compact. -/
lemma isFutureTrappedSet_inter_futureHorismos_iff (hpush : T.HasCausalTimelikePushUp)
    (hA : IsCompact A) :
    T.IsFutureTrappedSet (A ∩ T.futureHorismos A) ↔ IsCompact (T.futureHorismos A) := by
  conv_rhs => rw [← h.futureHorismos_inter_futureHorismos hpush hA]
  exact ⟨fun ht => ht.isCompact_futureHorismos, fun hc =>
    ⟨hA.isClosed.inter (h.isClosed_futureHorismos hA), T.isAchronal_inter_futureHorismos A, hc⟩⟩

end IsGloballyHyperbolic

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
