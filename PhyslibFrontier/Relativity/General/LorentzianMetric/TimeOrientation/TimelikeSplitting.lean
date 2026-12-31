/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.CausalDiamond.IsGloballyHyperbolic
/-!

# Timelike projection of the future horismos

## i. Overview

A timelike splitting labels observers by points of a space `S`. Their worldlines give
product coordinates on spacetime. No orthogonality or metric product is assumed.
In the application to Penrose's theorem the labels are points of a Cauchy surface.
The splitting is input here, not a consequence we derive from global hyperbolicity.

For a compact source in a globally hyperbolic spacetime with causal-timelike push-up,
a crossing of the future horismos persists for nearby observers. This gives an open
projection even on the horismos itself, without requiring a smooth boundary. A compact
horismos then forces the space of observers to be compact if it is connected and the
horismos is nonempty.

## ii. Key results

- `TimelikeSplitting.isOpenMap_project_futureHorismos` : openness at crossings.
- `TimelikeSplitting.not_isFutureTrappedSet` : the topological obstruction in Penrose's proof.

## iii. Table of contents

- A. Timelike splittings and achronal sets
- B. Stability of crossings
- C. Projection of the horismos
- D. Obstruction to trapping

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Section 3.5, proof of Theorem 3.9](https://arxiv.org/pdf/2206.05939#page=17).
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

open scoped Topology
open Filter Topology

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation)

/-!

## A. Timelike splittings and achronal sets

-/

/-- Product coordinates in which increasing the time coordinate at fixed spatial label
traces a future-directed timelike worldline. -/
structure TimelikeSplitting (S : Type*) [TopologicalSpace S] where
  /-- The event at a given spatial label and time. -/
  event : S × ℝ ≃ₜ M
  /-- Each observer travels towards the future at subluminal speed. -/
  timelike (s : S) : T.IsFutureDirectedTimelikeCurveOn (fun t => event (s, t)) univ

namespace TimelikeSplitting

variable {T} {S : Type*} [TopologicalSpace S] (F : T.TimelikeSplitting S)
  {A : Set M} {s : S} {a b t : ℝ}

/-- The spatial label of the observer passing through an event. -/
def project (p : M) : S := (F.event.symm p).1

@[simp]
lemma project_event (s : S) (t : ℝ) : F.project (F.event (s, t)) = s := by
  simp [project]

lemma continuous_project : Continuous F.project :=
  continuous_fst.comp F.event.symm.continuous

lemma continuous_event_left (t : ℝ) : Continuous (fun s => F.event (s, t)) :=
  F.event.continuous.comp (continuous_id.prodMk continuous_const)

/-- Later events on one observer's worldline lie in the chronological future of earlier ones. -/
lemma event_mem_chronologicalFuture (s : S) (hab : a < b) :
    F.event (s, b) ∈ T.chronologicalFuture (F.event (s, a)) :=
  (F.timelike s).apply_mem_chronologicalFuture ordConnected_univ (mem_univ a) (mem_univ b) hab

/-- Timelike projection distinguishes all events in an achronal set. -/
lemma injOn_project (h : T.IsAchronal A) : InjOn F.project A := by
  intro p hp q hq he
  obtain ⟨⟨s, a⟩, rfl⟩ := F.event.surjective p
  obtain ⟨⟨u, b⟩, rfl⟩ := F.event.surjective q
  rw [project_event, project_event] at he
  subst u
  have hab := h.subsingleton_preimage_inter (F.timelike s) ordConnected_univ
    (x := a) ⟨hp, mem_univ _⟩ (y := b) ⟨hq, mem_univ _⟩
  rw [hab]

/-!

## B. Stability of crossings

-/

/-- Before crossing a source's future horismos, an observer is outside that source's
causal future. -/
lemma event_notMem_causalFutureOfSet (hpush : T.HasCausalTimelikePushUp)
    (ht : F.event (s, t) ∈ T.futureHorismos A) (ha : a < t) :
    F.event (s, a) ∉ T.causalFutureOfSet A := by
  intro h
  obtain ⟨p, hp, hpa⟩ := mem_causalFutureOfSet_iff.mp h
  exact (mem_futureHorismos_iff.mp ht).2 p hp (hpush hpa (F.event_mem_chronologicalFuture s ha))

/-- After crossing a source's future horismos, an observer is inside that source's
chronological future. -/
lemma event_mem_chronologicalFutureOfSet (hpush : T.HasCausalTimelikePushUp)
    (ht : F.event (s, t) ∈ T.futureHorismos A) (hb : t < b) :
    F.event (s, b) ∈ T.chronologicalFutureOfSet A := by
  obtain ⟨p, hp, hpt⟩ := (mem_futureHorismos_iff.mp ht).1
  exact mem_chronologicalFutureOfSet_iff.mpr
    ⟨p, hp, hpush hpt (F.event_mem_chronologicalFuture s hb)⟩

variable [T2Space M] [I.Boundaryless]
  (hglob : T.IsGloballyHyperbolic) (hpush : T.HasCausalTimelikePushUp)

include hglob hpush

/-- In a globally hyperbolic spacetime with causal-timelike push-up, nearby observers cross the
future horismos of a compact source within any given open time interval around a crossing. -/
lemma eventually_existsUnique_mem_futureHorismos (hA : IsCompact A)
    (ht : F.event (s, t) ∈ T.futureHorismos A) (ha : a < t) (hb : t < b) :
    ∀ᶠ u in 𝓝 s, ∃! r, r ∈ Ioo a b ∧ F.event (u, r) ∈ T.futureHorismos A := by
  obtain ⟨c, hac, hct⟩ := exists_between ha
  obtain ⟨d, htd, hdb⟩ := exists_between hb
  have hcd := hct.trans htd
  have hc := (hglob.isClosed_causalFutureOfSet hA).isOpen_compl.mem_nhds
    (show F.event (s, c) ∈ (T.causalFutureOfSet A)ᶜ from
      F.event_notMem_causalFutureOfSet hpush ht hct)
  have hd := (T.isOpen_chronologicalFutureOfSet A).mem_nhds
    (F.event_mem_chronologicalFutureOfSet hpush ht htd)
  filter_upwards [(F.continuous_event_left c).continuousAt hc,
    (F.continuous_event_left d).continuousAt hd] with u hu hv
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := hglob.existsUnique_mem_futureHorismos hpush hA hcd.le
    ((F.timelike u).mono (subset_univ _) (uniqueDiffOn_Icc hcd)) hu
    (T.chronologicalFutureOfSet_subset_causalFutureOfSet A hv)
  refine ⟨r, ⟨⟨hac.trans_le hr.1, hr.2.trans_lt hdb⟩, hr'⟩, ?_⟩
  intro v hv'
  exact (isAchronal_futureHorismos hpush A).subsingleton_preimage_inter (F.timelike u)
    ordConnected_univ ⟨hv'.2, mem_univ _⟩ ⟨hr', mem_univ _⟩

/-!

## C. Projection of the horismos

-/

/-- In a globally hyperbolic spacetime with causal-timelike push-up, a neighborhood of a crossing
on the future horismos of a compact source projects onto a neighborhood of the observer's
spatial label. -/
lemma image_inter_futureHorismos_mem_nhds (hA : IsCompact A)
    (ht : F.event (s, t) ∈ T.futureHorismos A) {U : Set M} (hU : U ∈ 𝓝 (F.event (s, t))) :
    F.project '' (U ∩ T.futureHorismos A) ∈ 𝓝 s := by
  obtain ⟨W, hW, V, hV, hsub⟩ := mem_nhds_prod_iff.mp
    (F.event.continuous.continuousAt hU)
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [hW, F.eventually_existsUnique_mem_futureHorismos hglob hpush hA ht ha hb]
    with u hu hu'
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := hu'
  exact ⟨F.event (u, r), ⟨hsub (show (u, r) ∈ W ×ˢ V from ⟨hu, hab hr⟩), hr'⟩,
    F.project_event u r⟩

/-- In a globally hyperbolic spacetime with causal-timelike push-up, timelike projection is open
on the future horismos of a compact source. -/
lemma isOpenMap_project_futureHorismos (hA : IsCompact A) :
    IsOpenMap (fun p : T.futureHorismos A => F.project p) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨p, hp⟩, hpV, rfl⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := F.event.surjective p
  simp only [project_event]
  apply mem_of_superset (F.image_inter_futureHorismos_mem_nhds hglob hpush hA hp
    (hV.mem_nhds hpV))
  rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
  exact ⟨⟨q, hq'⟩, hq, rfl⟩

/-- In a globally hyperbolic spacetime with causal-timelike push-up, the future horismos of a
compact source is homeomorphic by projection to an open part of the observer space. -/
lemma isOpenEmbedding_project_futureHorismos (hA : IsCompact A) :
    IsOpenEmbedding (fun p : T.futureHorismos A => F.project p) := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨F.continuous_project.comp continuous_subtypeVal, ?_,
      F.isOpenMap_project_futureHorismos hglob hpush hA⟩
  intro p q he
  exact Subtype.ext (F.injOn_project (isAchronal_futureHorismos hpush A) p.property q.property he)

/-!

## D. Obstruction to trapping

-/

variable [T2Space S] [PreconnectedSpace S]

/-- In a globally hyperbolic spacetime with causal-timelike push-up, every observer meets the
future horismos of a nonempty future trapped set when the space of observers is connected. -/
lemma image_futureHorismos_eq_univ (h : T.IsFutureTrappedSet A) (ha : A.Nonempty) :
    F.project '' T.futureHorismos A = univ := by
  have hopen := (F.isOpenMap_project_futureHorismos hglob hpush h.isCompact).isOpen_range
  have ho : IsOpen (F.project '' T.futureHorismos A) := by
    rw [← Set.range_domRestrict]
    exact hopen
  exact IsClopen.eq_univ ⟨(h.isCompact_futureHorismos.image F.continuous_project).isClosed,
    ho⟩ ((h.isAchronal.nonempty_futureHorismos ha).image _)

/-- In a globally hyperbolic spacetime with causal-timelike push-up, each observer crosses the
future horismos of a nonempty future trapped set exactly once when the space of observers is
connected. -/
lemma existsUnique_event_mem_futureHorismos (h : T.IsFutureTrappedSet A) (ha : A.Nonempty)
    (s : S) : ∃! t, F.event (s, t) ∈ T.futureHorismos A := by
  have hs : s ∈ F.project '' T.futureHorismos A := by
    rw [F.image_futureHorismos_eq_univ hglob hpush h ha]
    exact mem_univ _
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨⟨u, t⟩, rfl⟩ := F.event.surjective p
  rw [project_event]
  refine ⟨t, hp, fun r hr => ?_⟩
  exact (isAchronal_futureHorismos hpush A).subsingleton_preimage_inter (F.timelike u)
    ordConnected_univ ⟨hr, mem_univ _⟩ ⟨hp, mem_univ _⟩

include F in
/-- In a globally hyperbolic spacetime with causal-timelike push-up, a nonempty future trapped set
forces a connected observer space to be compact. -/
lemma compactSpace_of_isFutureTrappedSet (h : T.IsFutureTrappedSet A) (ha : A.Nonempty) :
    CompactSpace S := by
  have hc := h.isCompact_futureHorismos.image F.continuous_project
  rw [F.image_futureHorismos_eq_univ hglob hpush h ha] at hc
  exact ⟨hc⟩

include F in
/-- In a globally hyperbolic spacetime with causal-timelike push-up, compactness of
a nonempty source and its future horismos forces a connected
observer space of a timelike splitting of the spacetime to be compact. -/
lemma compactSpace_of_isCompact_futureHorismos (hA : IsCompact A) (ha : A.Nonempty)
    (hc : IsCompact (T.futureHorismos A)) : CompactSpace S :=
  F.compactSpace_of_isFutureTrappedSet hglob hpush
    ((hglob.isFutureTrappedSet_inter_futureHorismos_iff hpush hA).mpr hc)
    (hglob.nonempty_inter_futureHorismos hA ha)

variable [NoncompactSpace S]
include F

/-- In a globally hyperbolic spacetime with causal-timelike push-up, a connected noncompact space
of observers excludes nonempty future trapped sets. -/
lemma not_isFutureTrappedSet (ha : A.Nonempty) : ¬ T.IsFutureTrappedSet A := by
  intro h
  have hc := F.compactSpace_of_isFutureTrappedSet hglob hpush h ha
  exact NoncompactSpace.noncompact_univ (X := S) isCompact_univ

/-- In a globally hyperbolic spacetime with causal-timelike push-up, with connected noncompact
observer space, the future horismos of a nonempty compact achronal source escapes every
compact region. -/
lemma exists_mem_futureHorismos_notMem (hA : IsCompact A) (hach : T.IsAchronal A)
    (ha : A.Nonempty) {K : Set M} (hK : IsCompact K) :
    ∃ p ∈ T.futureHorismos A, p ∉ K := by
  by_contra! h
  exact F.not_isFutureTrappedSet hglob hpush ha
    (hglob.isFutureTrappedSet_of_futureHorismos_subset hA hach hK h)

/-- Under global hyperbolicity and causal-timelike push-up a timelike splitting over a
connected noncompact observer space excludes compact future horismos for any nonempty
compact source. -/
lemma not_isCompact_futureHorismos (hA : IsCompact A) (ha : A.Nonempty) :
    ¬ IsCompact (T.futureHorismos A) := by
  intro hc
  have hs := F.compactSpace_of_isCompact_futureHorismos hglob hpush hA ha hc
  exact NoncompactSpace.noncompact_univ (X := S) isCompact_univ

/-- Under global hyperbolicity and causal-timelike push-up with a timelike splitting over a
connected noncompact observer space, the future horismos of any nonempty compact source
escapes every compact region even after removing the source. -/
lemma exists_mem_futureHorismos_sdiff_notMem (hA : IsCompact A) (ha : A.Nonempty)
    {K : Set M} (hK : IsCompact K) : ∃ p ∈ T.futureHorismos A \ A, p ∉ K := by
  by_contra! h
  apply F.not_isCompact_futureHorismos hglob hpush hA ha
  refine (hA.union hK).of_isClosed_subset (hglob.isClosed_futureHorismos hA) ?_
  intro p hp
  exact or_iff_not_imp_left.mpr fun hn => h p ⟨hp, hn⟩

end TimelikeSplitting

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
