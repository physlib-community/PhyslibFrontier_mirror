/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.CausalFutureOfSet
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.HasCausalTimelikePushUp
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.HasTimelikeCausalPushUp
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.ChronologicalFuture.IsAchronal
/-!

# Future horismos

## i. Overview

The future horismos of a set consists of events a signal can reach from the set but an
observer with mass cannot. Signals include the trivial journey from an event to itself.
Thus an achronal set lies in its own future horismos.

The push-up principle lets an observer travel between the endpoints of a causal journey
with a timelike leg. We give its two orders of travel as explicit hypotheses where needed.
Timelike-last push-up makes the future horismos of any set achronal.
Under the same push-up hypothesis, taking the future horismos twice gives the same
result as taking it once if the starting set is achronal.
Timelike-first push-up rules out a timelike shortcut from the set to any intermediate
point of a signal ending on its horismos. Such a shortcut would let a massive observer
reach the endpoint as well.

## ii. Key results

- `LorentzianMetric.TimeOrientation.isAchronal_iff_subset_futureHorismos` : a criterion for
  achronality.
- `LorentzianMetric.TimeOrientation.isAchronal_futureHorismos` : achronality under
  timelike-last push-up.
- `mem_futureHorismos_of_mem_futureHorismos_of_mem_causalFutureOfSet_of_mem_causalPast`
  signals from the set to its horismos stay on it under timelike-first push-up.

## iii. Table of contents

- A. Events on the future horismos
- B. Consequences of push-up
- C. The boundary of the causal future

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

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {A : Set M} {p q : M}

/-!

## A. Events on the future horismos

-/

/-- The future horismos of a set is its causal future minus its
chronological future. -/
def futureHorismos (A : Set M) : Set M :=
  T.causalFutureOfSet A \ T.chronologicalFutureOfSet A

@[simp]
lemma futureHorismos_singleton (p : M) :
    T.futureHorismos {p} = T.causalFuture p \ T.chronologicalFuture p := by
  simp [futureHorismos]

variable {T}

lemma mem_futureHorismos_iff : q ∈ T.futureHorismos A ↔
    (∃ p ∈ A, q ∈ T.causalFuture p) ∧ ∀ p ∈ A, q ∉ T.chronologicalFuture p := by
  simp [futureHorismos, mem_causalFutureOfSet_iff, mem_chronologicalFutureOfSet_iff]

/-- A set is achronal precisely when it lies in its own future horismos. -/
lemma isAchronal_iff_subset_futureHorismos : T.IsAchronal A ↔ A ⊆ T.futureHorismos A := by
  constructor
  · exact fun h q hq ↦ mem_futureHorismos_iff.mpr
      ⟨⟨q, hq, T.self_mem_causalFuture q⟩, fun _ hp ↦ h hp hq⟩
  · exact fun h _ hp _ hq ↦ (mem_futureHorismos_iff.mp (h hq)).2 _ hp

lemma IsAchronal.subset_futureHorismos (h : T.IsAchronal A) : A ⊆ T.futureHorismos A :=
  isAchronal_iff_subset_futureHorismos.mp h

/-- The future horismos of a nonempty achronal set is nonempty. -/
lemma IsAchronal.nonempty_futureHorismos (h : T.IsAchronal A)
    (ha : A.Nonempty) : (T.futureHorismos A).Nonempty :=
  ha.mono h.subset_futureHorismos

/-- The part of any set lying on its own future horismos is achronal. -/
lemma isAchronal_inter_futureHorismos (T : g.TimeOrientation) (A : Set M) :
    T.IsAchronal (A ∩ T.futureHorismos A) :=
  fun _ hp _ hq ↦ (mem_futureHorismos_iff.mp hq.2).2 _ hp.1

/-!

## B. Consequences of push-up

-/

/-- Under timelike-last push-up, the future horismos of any set is achronal. -/
lemma isAchronal_futureHorismos
    (hpush : T.HasCausalTimelikePushUp) (A : Set M) : T.IsAchronal (T.futureHorismos A) := by
  intro p hp q hq hpq
  obtain ⟨x, hx, hxp⟩ := (mem_futureHorismos_iff.mp hp).1
  exact (mem_futureHorismos_iff.mp hq).2 x hx (hpush hxp hpq)

/-- Under timelike-first push-up, every signal from a set to its future horismos
stays on that horismos. -/
lemma mem_futureHorismos_of_mem_futureHorismos_of_mem_causalFutureOfSet_of_mem_causalPast
    (hpush : T.HasTimelikeCausalPushUp) (hq : q ∈ T.futureHorismos A)
    (hp : p ∈ T.causalFutureOfSet A) (hpq : p ∈ T.causalPast q) :
    p ∈ T.futureHorismos A := by
  obtain ⟨y, hy, hyp⟩ := mem_causalFutureOfSet_iff.mp hp
  refine mem_futureHorismos_iff.mpr ⟨⟨y, hy, hyp⟩, fun x hx hxp ↦ ?_⟩
  exact (mem_futureHorismos_iff.mp hq).2 x hx (hpush hxp (mem_causalPast_iff.mp hpq))

/-- Under timelike-last push-up, the future horismos of an achronal set is unchanged
by taking its future horismos again. -/
lemma futureHorismos_futureHorismos_of_isAchronal
    (hpush : T.HasCausalTimelikePushUp) (hA : T.IsAchronal A) :
    T.futureHorismos (T.futureHorismos A) = T.futureHorismos A := by
  refine Subset.antisymm ?_ (isAchronal_futureHorismos hpush A).subset_futureHorismos
  intro q hq
  obtain ⟨⟨p, hp, hpq⟩, hn⟩ := mem_futureHorismos_iff.mp hq
  obtain ⟨x, hx, hxp⟩ := (mem_futureHorismos_iff.mp hp).1
  exact mem_futureHorismos_iff.mpr ⟨⟨x, hx, mem_causalFuture_trans hxp hpq⟩,
    fun y hy ↦ hn y (hA.subset_futureHorismos hy)⟩

/-!

## C. The boundary of the causal future

-/

variable [I.Boundaryless]

/-- With timelike-last push-up, the future horismos of a set consists of the events on
the boundary of its causal future that a causal signal from the set can reach. -/
lemma HasCausalTimelikePushUp.futureHorismos_eq_inter_frontier_causalFutureOfSet
    (h : T.HasCausalTimelikePushUp) (A : Set M) :
    T.futureHorismos A = T.causalFutureOfSet A ∩ frontier (T.causalFutureOfSet A) := by
  rw [frontier, h.interior_causalFutureOfSet]
  ext q
  exact ⟨fun hq ↦ ⟨hq.1, subset_closure hq.1, hq.2⟩, fun hq ↦ ⟨hq.1, hq.2.2⟩⟩

/-- With timelike-last push-up the horismos fills the boundary of the source's causal
future exactly when that future is closed. -/
lemma HasCausalTimelikePushUp.futureHorismos_eq_frontier_causalFutureOfSet_iff
    (h : T.HasCausalTimelikePushUp) (A : Set M) :
    T.futureHorismos A = frontier (T.causalFutureOfSet A) ↔ IsClosed (T.causalFutureOfSet A) := by
  rw [h.futureHorismos_eq_inter_frontier_causalFutureOfSet, inter_eq_right,
    frontier_subset_iff_isClosed]

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
