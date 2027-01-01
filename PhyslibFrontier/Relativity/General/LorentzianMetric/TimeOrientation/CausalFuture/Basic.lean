/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Logic.Relation
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedCurve.Basic
/-!

# The causal future of an event

## i. Overview

The causal future `J⁺(p)` of an event `p` contains the events which a signal from `p` can reach.
The signal may be a massive particle or a light ray, and it may change direction on the way. So it
follows a chain of finitely many future-directed curves, each of which starts where the last one
ends. The empty chain is allowed, so `p` itself is in its causal future.

The causal past `J⁻(p)` contains the events from which a signal can reach `p`. It is the causal
future for the reverse time orientation.

Steinbauer writes `p ≤ q` if `q` is in the causal future of `p`, and joins the events by a single
locally Lipschitz curve. Here the curves are piecewise continuously differentiable, as in the book
of O'Neill, where they are piecewise smooth.

## ii. Key results

- `LorentzianMetric.TimeOrientation.causalFuture` : the events which a signal from a given event
  can reach.
- `LorentzianMetric.TimeOrientation.causalPast` : the events from which a signal can reach a given
  event.
- `LorentzianMetric.TimeOrientation.mem_causalFuture_trans` : two successive signals lead into the
  causal future.
- `LorentzianMetric.TimeOrientation.mem_causalPast_iff` : `p` is in the causal past of `q` exactly
  when `q` is in the causal future of `p`.

## iii. Table of contents

- A. The causal future
- B. The causal past

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (the causal relation and the causal future),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS2>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 14, the section on
  causality relations. [ref: oneill1983semi]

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

## A. The causal future

-/

/-- The causal future `J⁺(p)` of an event `p`. It contains `p` and the events which can be reached
from `p` along a chain of finitely many future-directed curves. These are the events which a
signal from `p` can reach. -/
def causalFuture (p : M) : Set M :=
  {q | Relation.ReflTransGen (fun x y ↦ ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧
    T.IsFutureDirectedCurveOn γ (Icc a b) ∧ γ a = x ∧ γ b = y) p q}

/-- Every event is in its own causal future. -/
lemma self_mem_causalFuture (p : M) : p ∈ T.causalFuture p := Relation.ReflTransGen.refl

variable {T}

/-- If a signal travels from `p` to `q` and another one from `q` to `r`, then `r` is in the causal
future of `p`. -/
lemma mem_causalFuture_trans (hpq : q ∈ T.causalFuture p) (hqr : r ∈ T.causalFuture q) :
    r ∈ T.causalFuture p :=
  Relation.ReflTransGen.trans hpq hqr

/-- An event `q` is in the causal future of `p` exactly when the causal future of `q` is part of
the causal future of `p`. -/
lemma causalFuture_subset_causalFuture_iff :
    T.causalFuture q ⊆ T.causalFuture p ↔ q ∈ T.causalFuture p :=
  ⟨fun h ↦ h (T.self_mem_causalFuture q), fun h _ ↦ mem_causalFuture_trans h⟩

/-- On a future-directed curve the later events are in the causal future of the earlier ones. -/
lemma IsFutureDirectedCurveOn.apply_mem_causalFuture {γ : ℝ → M} {s : Set ℝ}
    (h : T.IsFutureDirectedCurveOn γ s) (hs : s.OrdConnected) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≤ b) : γ b ∈ T.causalFuture (γ a) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact T.self_mem_causalFuture _
  · exact Relation.ReflTransGen.single
      ⟨γ, a, b, hab, h.mono (hs.out ha hb) (uniqueDiffOn_Icc hab), rfl, rfl⟩

/-- If a signal can travel from `p` to `q`, then for the reverse time orientation a signal can
travel from `q` to `p`. -/
lemma mem_neg_causalFuture (h : q ∈ T.causalFuture p) : p ∈ (-T).causalFuture q := by
  refine Relation.ReflTransGen.mono ?_ _ _ h.swap
  rintro x y ⟨γ, a, b, hab, hγ, rfl, rfl⟩
  exact ⟨γ ∘ Neg.neg, -b, -a, neg_lt_neg hab,
    hγ.comp_neg (fun t ht ↦ ⟨le_neg_of_le_neg ht.2, neg_le_of_neg_le ht.1⟩)
      (uniqueDiffOn_Icc (neg_lt_neg hab)), by simp, by simp⟩

/-!

## B. The causal past

-/

variable (T) in
/-- The causal past `J⁻(p)` of an event `p`. It is the causal future of `p` for the reverse time
orientation, and it contains the events from which a signal can reach `p`. -/
noncomputable def causalPast (p : M) : Set M := (-T).causalFuture p

/-- An event `p` is in the causal past of `q` exactly when `q` is in the causal future of `p`. -/
lemma mem_causalPast_iff : p ∈ T.causalPast q ↔ q ∈ T.causalFuture p :=
  ⟨fun h ↦ by simpa using mem_neg_causalFuture h, mem_neg_causalFuture⟩

variable (T) in
/-- Every event is in its own causal past. -/
lemma self_mem_causalPast (p : M) : p ∈ T.causalPast p := (-T).self_mem_causalFuture p

/-- If `p` is in the causal past of `q`, and `q` is in the causal past of `r`, then `p` is in the
causal past of `r`. -/
lemma mem_causalPast_trans (hpq : p ∈ T.causalPast q) (hqr : q ∈ T.causalPast r) :
    p ∈ T.causalPast r :=
  mem_causalFuture_trans hqr hpq

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
