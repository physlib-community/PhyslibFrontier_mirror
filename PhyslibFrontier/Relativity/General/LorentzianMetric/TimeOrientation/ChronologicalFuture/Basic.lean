/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.CausalFuture.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedTimelikeCurve.Basic
/-!

# The chronological future of an event

## i. Overview

The chronological future `I⁺(p)` of an event `p` contains the events which an observer with mass,
who starts at `p`, can reach. The observer may change velocity abruptly on the way. So the observer
follows a chain of finitely many future-directed timelike curves, each of which starts where the
last one ends. The chain is not empty, so `p` is in its own chronological future only if a timelike
chain leads from `p` back to `p`.

The chronological past `I⁻(p)` contains the events from which such an observer can reach `p`. It is
the chronological future for the reverse time orientation.

The chronological future is part of the causal future. Unlike the causal future, it is always open.

Steinbauer writes `p ≪ q` if `q` is in the chronological future of `p`, and joins the events by a
single locally Lipschitz curve. Here the curves are piecewise continuously differentiable, as in
the book of O'Neill, where they are piecewise smooth.

## ii. Key results

- `LorentzianMetric.TimeOrientation.chronologicalFuture` : the events which an observer can reach
  from a given event.
- `LorentzianMetric.TimeOrientation.chronologicalPast` : the events from which an observer can
  reach a given event.
- `LorentzianMetric.TimeOrientation.chronologicalFuture_subset_causalFuture` : the chronological
  future is part of the causal future.
- `LorentzianMetric.TimeOrientation.isOpen_chronologicalFuture` : the chronological future is open.
- `LorentzianMetric.TimeOrientation.isOpen_chronologicalPast` : the chronological past is open.

## iii. Table of contents

- A. The chronological future
- B. The chronological past
- C. Openness
- D. Nearby events

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (the chronological relation, and that the chronological future is open),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS2>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 14, the section on
  causality relations. [ref: oneill1983semi]

-/

@[expose] public section

open Set Filter

open scoped Manifold ContDiff Topology

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} (T : g.TimeOrientation) {p q r : M}

/-!

## A. The chronological future

-/

/-- The chronological future `I⁺(p)` of an event `p`. It contains the events which can be reached
from `p` along a non-empty chain of finitely many future-directed timelike curves. These are the
events which an observer with mass who starts at `p` can reach. -/
def chronologicalFuture (p : M) : Set M :=
  {q | Relation.TransGen (fun x y ↦ ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧
    T.IsFutureDirectedTimelikeCurveOn γ (Icc a b) ∧ γ a = x ∧ γ b = y) p q}

/-- An event which an observer can reach from `p` can also be reached by a signal from `p`. -/
lemma chronologicalFuture_subset_causalFuture (p : M) :
    T.chronologicalFuture p ⊆ T.causalFuture p := fun _ h ↦
  Relation.ReflTransGen.mono (fun _ _ ⟨γ, a, b, hab, hγ, ha, hb⟩ ↦
    ⟨γ, a, b, hab, hγ.toIsFutureDirectedCurveOn, ha, hb⟩) _ _ (Relation.TransGen.to_reflTransGen h)

variable {T}

/-- If an observer can travel from `p` to `q` and another one from `q` to `r`, then `r` is in the
chronological future of `p`. -/
lemma mem_chronologicalFuture_trans (hpq : q ∈ T.chronologicalFuture p)
    (hqr : r ∈ T.chronologicalFuture q) : r ∈ T.chronologicalFuture p :=
  Relation.TransGen.trans hpq hqr

/-- On a future-directed timelike curve the later events are in the chronological future of the
earlier ones. -/
lemma IsFutureDirectedTimelikeCurveOn.apply_mem_chronologicalFuture {γ : ℝ → M} {s : Set ℝ}
    (h : T.IsFutureDirectedTimelikeCurveOn γ s) (hs : s.OrdConnected) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a < b) : γ b ∈ T.chronologicalFuture (γ a) :=
  Relation.TransGen.single
    ⟨γ, a, b, hab, h.mono (hs.out ha hb) (uniqueDiffOn_Icc hab), rfl, rfl⟩

/-- If an observer can travel from `p` to `q`, then for the reverse time orientation an observer can
travel from `q` to `p`. -/
lemma mem_neg_chronologicalFuture (h : q ∈ T.chronologicalFuture p) :
    p ∈ (-T).chronologicalFuture q := by
  refine Relation.TransGen.mono ?_ _ _ (Relation.TransGen.swap _ _ h)
  rintro x y ⟨γ, a, b, hab, hγ, rfl, rfl⟩
  exact ⟨γ ∘ Neg.neg, -b, -a, neg_lt_neg hab,
    hγ.comp_neg (fun t ht ↦ ⟨le_neg_of_le_neg ht.2, neg_le_of_neg_le ht.1⟩)
      (uniqueDiffOn_Icc (neg_lt_neg hab)), by simp, by simp⟩

/-!

## B. The chronological past

-/

variable (T) in
/-- The chronological past `I⁻(p)` of an event `p`. It is the chronological future of `p` for the
reverse time orientation, and it contains the events from which an observer can reach `p`. -/
noncomputable def chronologicalPast (p : M) : Set M := (-T).chronologicalFuture p

/-- An event `p` is in the chronological past of `q` exactly when `q` is in the chronological
future of `p`. -/
lemma mem_chronologicalPast_iff : p ∈ T.chronologicalPast q ↔ q ∈ T.chronologicalFuture p :=
  ⟨fun h ↦ by simpa using mem_neg_chronologicalFuture h, mem_neg_chronologicalFuture⟩

variable (T) in
/-- An event from which an observer can reach `p` can also send a signal to `p`. -/
lemma chronologicalPast_subset_causalPast (p : M) : T.chronologicalPast p ⊆ T.causalPast p :=
  (-T).chronologicalFuture_subset_causalFuture p

/-- If `p` is in the chronological past of `q`, and `q` is in the chronological past of `r`, then
`p` is in the chronological past of `r`. -/
lemma mem_chronologicalPast_trans (hpq : p ∈ T.chronologicalPast q)
    (hqr : q ∈ T.chronologicalPast r) : p ∈ T.chronologicalPast r :=
  mem_chronologicalFuture_trans hqr hpq

/-!

## C. Openness

-/

variable (T) in
/-- The chronological future of an event is open. So an observer who can reach an event can also
reach every event close enough to it. -/
lemma isOpen_chronologicalFuture (p : M) : IsOpen (T.chronologicalFuture p) := by
  refine isOpen_iff_eventually.mpr fun q hq ↦ ?_
  obtain ⟨r, hpr, γ, a, b, hab, hγ, rfl, rfl⟩ := Relation.TransGen.tail'_iff.mp hq
  filter_upwards [hγ.eventually_exists_isFutureDirectedTimelikeCurveOn hab]
    with q' ⟨c, hc, σ, hσ, hσc, hσb⟩
  refine Relation.TransGen.trans_right ?_
    (Relation.TransGen.single ⟨σ, c, b, hc.2, hσ, hσc, hσb⟩)
  rcases hc.1.eq_or_lt with rfl | hac
  · exact hpr
  · exact hpr.tail ⟨γ, a, c, hac,
      hγ.mono (Icc_subset_Icc_right hc.2.le) (uniqueDiffOn_Icc hac), rfl, rfl⟩

variable (T) in
/-- The chronological past of an event is open. -/
lemma isOpen_chronologicalPast (p : M) : IsOpen (T.chronologicalPast p) :=
  (-T).isOpen_chronologicalFuture p

/-!

## D. Nearby events

-/

variable (T) [I.Boundaryless]

/-- Every neighbourhood of an event contains a distinct event in its chronological future. -/
lemma self_mem_closure_chronologicalFuture_sdiff_singleton (p : M) : p ∈
    closure (T.chronologicalFuture p \ {p}) := by
  refine mem_closure_iff.mpr fun S hS hp ↦ ?_
  set φ := extChartAt I p
  set w : E := T p
  have hinv : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp
    (T.eventually_isTimelike_and_isFutureDirected_extChartAt_symm p (w := w)
      (T.isTimelike p) (T.isFutureDirected_apply p))
  have ht : φ.target ∈ 𝓝 (φ p) := extChartAt_target_mem_nhds p
  rw [nhdsWithin_eq_nhds.mpr ht] at hU
  have hs : φ.symm ⁻¹' S ∈ 𝓝 (φ p) :=
    (continuousAt_extChartAt_symm p).preimage_mem_nhds (hS.mem_nhds (hinv.symm ▸ hp))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem ht hs))
  have hlim : Tendsto (fun t : ℝ ↦ φ p + t • w) (𝓝[>] 0) (𝓝 (φ p)) := by
    have hc : Continuous (fun t : ℝ ↦ φ p + t • w) := by fun_prop
    simpa only [zero_smul, add_zero] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t, ht0, hy⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually (Metric.ball_mem_nhds _ hr))).exists
  have ht' : 0 < t := ht0
  obtain ⟨σ, hσ, h₀, h₁⟩ := exists_isFutureDirectedTimelikeCurveOn_of_convex (T := T)
    (x := p) (convex_ball _ _) (fun _ h ↦ (hball h).2.1) ht' (Metric.mem_ball_self hr) hy
    fun y h ↦ hUV (mk_mem_prod (hball h).1 (by
      simp only [sub_zero, add_sub_cancel_left, inv_smul_smul₀ ht'.ne']
      exact mem_of_mem_nhds hV))
  refine ⟨_, (hball hy).2.2, Relation.TransGen.single ⟨σ, 0, t, ht', hσ, h₀.trans hinv, h₁⟩, ?_⟩
  intro he
  have heq : φ.symm (φ p + t • w) = p := he
  have hz := (φ.right_inv (hball hy).2.1).symm.trans (congrArg φ heq)
  exact smul_ne_zero ht'.ne' (show w ≠ 0 from (T.isTimelike p).ne_zero)
    (add_left_cancel (hz.trans (add_zero _).symm))

/-- Every neighbourhood of an event contains an event in its chronological future. -/
lemma self_mem_closure_chronologicalFuture (p : M) : p ∈ closure (T.chronologicalFuture p) :=
  closure_mono sdiff_subset (T.self_mem_closure_chronologicalFuture_sdiff_singleton p)

/-- Every neighbourhood of an event contains an event in its chronological past. -/
lemma self_mem_closure_chronologicalPast (p : M) : p ∈ closure (T.chronologicalPast p) :=
  (-T).self_mem_closure_chronologicalFuture p

/-- Finitely many emitters suffice to reach every event in a compact region by timelike
signals. -/
lemma exists_finset_chronologicalFuture_cover {A : Set M} (hA : IsCompact A) :
    ∃ s : Finset M, A ⊆ ⋃ p ∈ s, T.chronologicalFuture p := by
  apply hA.elim_finite_subcover _ T.isOpen_chronologicalFuture
  intro x _
  obtain ⟨p, -, hp⟩ := mem_closure_iff.mp (T.self_mem_closure_chronologicalPast x)
    univ isOpen_univ (mem_univ _)
  exact mem_iUnion.mpr ⟨p, mem_chronologicalPast_iff.mp hp⟩

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
