/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import PhyslibFrontier.Mathematics.ForMathlib.Geometry.Manifold.VelocityWithin
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.Basic
/-!

# Future-directed curves

## i. Overview

Massive particles and light rays move through spacetime along curves whose velocity is
future-directed. The velocity is never zero and never spacelike, so nothing overtakes light.

A curve is a function `γ : ℝ → M`, studied on a set `s` of parameters. In the applications `s` is
an interval. The curve is continuously differentiable on `s`. A curve with corners, such as a light
ray which is reflected by mirrors, is a chain of several such curves.

Being future-directed does not depend on the parameter of the curve, as long as a new parameter
increases with the old one. A curve run backwards is future-directed for the reverse time
orientation.

## ii. Key results

- `LorentzianMetric.TimeOrientation.IsFutureDirectedCurveOn` : a curve with future-directed
  velocity, the path of a massive particle or a light ray.
- `LorentzianMetric.TimeOrientation.IsFutureDirectedCurveOn.comp` : a change to an increasing
  parameter keeps a curve future-directed.
- `LorentzianMetric.TimeOrientation.IsFutureDirectedCurveOn.comp_neg` : a future-directed curve
  run backwards is future-directed for the reverse time orientation.

## iii. Table of contents

- A. Future-directed curves
- B. Parts of curves and changes of parameter

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (causal curves, there locally Lipschitz),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS2>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 14, the section on
  causality relations (future-pointing causal curves). [ref: oneill1983semi]

-/

@[expose] public section

open Set Manifold

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} {T : g.TimeOrientation} {γ : ℝ → M} {s u : Set ℝ}

/-!

## A. Future-directed curves

-/

variable (T) in
/-- The curve `γ` is future-directed on the set `s` of parameters if it is continuously
differentiable there and its velocity is a future-directed vector. It is the path of a massive
particle or a light ray. -/
structure IsFutureDirectedCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- The curve is continuously differentiable. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ) I 1 γ s
  /-- The velocity is future-directed. -/
  isFutureDirected (t : ℝ) (ht : t ∈ s) : T.IsFutureDirected (velocityWithin I γ s t)

/-!

## B. Parts of curves and changes of parameter

-/

namespace IsFutureDirectedCurveOn

/-- A future-directed curve has a velocity at each of its events. -/
lemma mdifferentiableWithinAt (h : T.IsFutureDirectedCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    MDifferentiableWithinAt 𝓘(ℝ) I γ s t :=
  (h.contMDiffOn t ht).mdifferentiableWithinAt one_ne_zero

/-- A part of a future-directed curve is future-directed. -/
lemma mono (h : T.IsFutureDirectedCurveOn γ s) (hus : u ⊆ s) (hu : UniqueDiffOn ℝ u) :
    T.IsFutureDirectedCurveOn γ u where
  contMDiffOn := h.contMDiffOn.mono hus
  isFutureDirected t ht := by
    rw [velocityWithin_mono (h.mdifferentiableWithinAt (hus ht)) hus (hu t ht)]
    exact h.isFutureDirected t (hus ht)

/-- A future-directed curve stays future-directed if its parameter is replaced by a new one, `f`,
which increases with a positive derivative. -/
lemma comp (h : T.IsFutureDirectedCurveOn γ s) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f u)
    (hus : MapsTo f u s) (hu : UniqueDiffOn ℝ u) (hf' : ∀ t ∈ u, 0 < derivWithin f u t) :
    T.IsFutureDirectedCurveOn (γ ∘ f) u where
  contMDiffOn := h.contMDiffOn.comp hf.contMDiffOn hus
  isFutureDirected t ht := by
    rw [velocityWithin_comp (h.mdifferentiableWithinAt (hus ht))
      (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt hus (hu t ht)]
    exact (h.isFutureDirected (f t) (hus ht)).smul (hf' t ht)

/-- A future-directed curve run backwards is future-directed for the reverse time orientation. -/
lemma comp_neg (h : T.IsFutureDirectedCurveOn γ s) (hus : MapsTo Neg.neg u s)
    (hu : UniqueDiffOn ℝ u) : (-T).IsFutureDirectedCurveOn (γ ∘ Neg.neg) u where
  contMDiffOn := h.contMDiffOn.comp contDiff_neg.contMDiff.contMDiffOn hus
  isFutureDirected t ht := by
    rw [velocityWithin_comp_neg (h.mdifferentiableWithinAt (hus ht)) hus (hu t ht),
      neg_isFutureDirected_iff, isPastDirected_neg_iff]
    exact h.isFutureDirected (-t) (hus ht)

end IsFutureDirectedCurveOn

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
