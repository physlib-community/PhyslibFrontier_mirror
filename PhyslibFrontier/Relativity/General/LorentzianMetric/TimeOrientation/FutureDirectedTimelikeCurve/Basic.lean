/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedCurve.Basic
/-!

# Future-directed timelike curves

## i. Overview

A massive particle, such as an observer, moves through spacetime along a curve whose velocity is
timelike and future-directed. Light rays are excluded, since their velocity is null.

A timelike velocity stays timelike under a small enough change. So the end of such a curve can be
bent to reach any event close enough to its last one. To do so, leave the curve shortly before its
end, and follow a straight line in a coordinate chart. This is the reason why the chronological
future of an event is open.

## ii. Key results

- `LorentzianMetric.TimeOrientation.IsFutureDirectedTimelikeCurveOn` : a curve with timelike
  future-directed velocity, the path of a massive particle.
- `LorentzianMetric.TimeOrientation.exists_isFutureDirectedTimelikeCurveOn_of_convex` : a straight
  line in a coordinate chart with such velocities is a future-directed timelike curve.
- `LorentzianMetric.TimeOrientation.IsFutureDirectedTimelikeCurveOn.`
  `eventually_exists_isFutureDirectedTimelikeCurveOn` : a massive particle can leave its path
  shortly before the end to reach any nearby event.

## iii. Table of contents

- A. Future-directed timelike curves
- B. Straight lines in a chart
- C. Parts of curves and changes of parameter
- D. Reaching nearby events

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (timelike curves, there locally Lipschitz),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS2>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 14, the section on
  causality relations (future-pointing timelike curves). [ref: oneill1983semi]

-/

@[expose] public section

open Bundle Set Manifold Filter

open scoped Manifold ContDiff Topology

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

namespace TimeOrientation

variable {g : LorentzianMetric I n M} {T : g.TimeOrientation} {γ : ℝ → M} {s u : Set ℝ}

/-!

## A. Future-directed timelike curves

-/

variable (T) in
/-- The curve `γ` is future-directed and timelike on the set `s` of parameters if it is
future-directed there and its velocity is timelike. It is the path of a massive particle. -/
structure IsFutureDirectedTimelikeCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop
    extends T.IsFutureDirectedCurveOn γ s where
  /-- The velocity is timelike. -/
  isTimelike (t : ℝ) (ht : t ∈ s) : g.IsTimelike (velocityWithin I γ s t)

/-!

## B. Straight lines in a chart

-/

/-- Two positions `y₀` and `y₁` in a convex part `C` of the chart at an event `x` are joined by a
future-directed timelike curve if the velocity of the straight line from `y₀` to `y₁` is
future-directed and timelike everywhere on `C`. -/
lemma exists_isFutureDirectedTimelikeCurveOn_of_convex {x : M} {C : Set E} {y₀ y₁ : E} {c b : ℝ}
    (hC : Convex ℝ C) (hCt : C ⊆ (extChartAt I x).target) (hcb : c < b) (hy₀ : y₀ ∈ C)
    (hy₁ : y₁ ∈ C)
    (h : ∀ y ∈ C,
      g.IsTimelike (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target y
          ((b - c)⁻¹ • (y₁ - y₀))) ∧
        T.IsFutureDirected (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target
          y ((b - c)⁻¹ • (y₁ - y₀)))) :
    ∃ σ : ℝ → M, T.IsFutureDirectedTimelikeCurveOn σ (Icc c b) ∧
      σ c = (extChartAt I x).symm y₀ ∧ σ b = (extChartAt I x).symm y₁ := by
  set φ := extChartAt I x
  set v : E := (b - c)⁻¹ • (y₁ - y₀) with hv
  set y : ℝ → E := fun t ↦ y₀ + (t - c) • v
  have hbc : 0 < b - c := sub_pos.mpr hcb
  have hyC : MapsTo y (Icc c b) C := by
    intro t ht
    have hyt : y t = y₀ + ((t - c) / (b - c)) • (y₁ - y₀) := by
      simp only [y, hv, smul_smul, div_eq_mul_inv]
    rw [hyt]
    exact hC.add_smul_sub_mem hy₀ hy₁ ⟨div_nonneg (sub_nonneg.mpr ht.1) hbc.le,
      div_le_one_of_le₀ (sub_le_sub_right ht.2 c) hbc.le⟩
  have hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ.symm φ.target := contMDiffOn_extChartAt_symm x
  have hys : ContDiff ℝ 1 y := by fun_prop
  have hy' (t : ℝ) : HasDerivAt y v t := by
    have h1 := (((hasDerivAt_id t).sub_const c).smul_const v).const_add y₀
    rw [one_smul] at h1
    exact h1
  have hσ (t : ℝ) (ht : t ∈ Icc c b) :
      (⟨(φ.symm ∘ y) t, velocityWithin I (φ.symm ∘ y) (Icc c b) t⟩ : TangentBundle I M) =
        ⟨φ.symm (y t), mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target (y t) v⟩ := by
    have hu := uniqueDiffOn_Icc hcb t ht
    rw [velocityWithin_map (hφ.mdifferentiableOn one_ne_zero _ (hCt (hyC ht)))
      (hy' t).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (hyC.mono_right hCt) hu,
      velocityWithin_eq_derivWithin, (hy' t).hasDerivWithinAt.derivWithin hu]
    rfl
  have hσO (t : ℝ) (ht : t ∈ Icc c b) :
      (⟨(φ.symm ∘ y) t, velocityWithin I (φ.symm ∘ y) (Icc c b) t⟩ : TangentBundle I M) ∈
        {u | g.IsTimelike u.2 ∧ T.IsFutureDirected u.2} := by
    rw [hσ t ht]
    exact h _ (hyC ht)
  refine ⟨φ.symm ∘ y, ⟨⟨hφ.comp hys.contMDiff.contMDiffOn (hyC.mono_right hCt),
    fun t ht ↦ (hσO t ht).2⟩, fun t ht ↦ (hσO t ht).1⟩, ?_, ?_⟩
  · simp [y]
  · simp [y, hv, smul_inv_smul₀ hbc.ne']

/-!

## C. Parts of curves and changes of parameter

-/

namespace IsFutureDirectedTimelikeCurveOn

/-- A part of a future-directed timelike curve is future-directed and timelike. -/
lemma mono (h : T.IsFutureDirectedTimelikeCurveOn γ s) (hus : u ⊆ s) (hu : UniqueDiffOn ℝ u) :
    T.IsFutureDirectedTimelikeCurveOn γ u where
  toIsFutureDirectedCurveOn := h.toIsFutureDirectedCurveOn.mono hus hu
  isTimelike t ht := by
    rw [velocityWithin_mono (h.mdifferentiableWithinAt (hus ht)) hus (hu t ht)]
    exact h.isTimelike t (hus ht)

/-- A future-directed timelike curve stays one if its parameter is replaced by a new one, `f`,
which increases with a positive derivative. -/
lemma comp (h : T.IsFutureDirectedTimelikeCurveOn γ s) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f u)
    (hus : MapsTo f u s) (hu : UniqueDiffOn ℝ u) (hf' : ∀ t ∈ u, 0 < derivWithin f u t) :
    T.IsFutureDirectedTimelikeCurveOn (γ ∘ f) u where
  toIsFutureDirectedCurveOn := h.toIsFutureDirectedCurveOn.comp hf hus hu hf'
  isTimelike t ht := by
    rw [velocityWithin_comp (h.mdifferentiableWithinAt (hus ht))
      (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt hus (hu t ht),
      isTimelike_smul_iff (hf' t ht).ne']
    exact h.isTimelike (f t) (hus ht)

/-- A future-directed timelike curve run backwards is future-directed and timelike for the reverse
time orientation. -/
lemma comp_neg (h : T.IsFutureDirectedTimelikeCurveOn γ s) (hus : MapsTo Neg.neg u s)
    (hu : UniqueDiffOn ℝ u) : (-T).IsFutureDirectedTimelikeCurveOn (γ ∘ Neg.neg) u where
  toIsFutureDirectedCurveOn := h.toIsFutureDirectedCurveOn.comp_neg hus hu
  isTimelike t ht := by
    rw [velocityWithin_comp_neg (h.mdifferentiableWithinAt (hus ht)) hus (hu t ht),
      isTimelike_neg_iff]
    exact h.isTimelike (-t) (hus ht)

/-!

## D. Reaching nearby events

-/

/-- Every event `q` close enough to the last event `γ b` of a future-directed timelike curve can be
reached by a future-directed timelike curve `σ` which starts at an earlier event `γ c` of the
curve. -/
lemma eventually_exists_isFutureDirectedTimelikeCurveOn {a b : ℝ}
    (h : T.IsFutureDirectedTimelikeCurveOn γ (Icc a b)) (hab : a < b) :
    ∀ᶠ q in 𝓝 (γ b), ∃ c ∈ Ico a b, ∃ σ : ℝ → M,
      T.IsFutureDirectedTimelikeCurveOn σ (Icc c b) ∧ σ c = γ c ∧ σ b = q := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  set φ := extChartAt I (γ b)
  set w : E := velocityWithin I γ (Icc a b) b
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp
    (T.eventually_isTimelike_and_isFutureDirected_extChartAt_symm (γ b) (w := w)
      (h.isTimelike b hb) (h.isFutureDirected b hb))
  obtain ⟨V', hV'V, hV', hwV'⟩ := mem_nhds_iff.mp hV
  have hU' : U ∩ φ.target ∈ 𝓝[range I] (φ (γ b)) := by
    rw [← nhdsWithin_extChartAt_target_eq]
    exact inter_mem hU self_mem_nhdsWithin
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.mp hU'
  have hslope : Tendsto (slope (φ ∘ γ) b) (𝓝[Ico a b] b) (𝓝 w) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_extChartAt_comp
      (h.mdifferentiableWithinAt hb) (uniqueDiffOn_Icc hab b hb))).mono_left <|
      nhdsWithin_mono b fun t ht ↦ ⟨Ico_subset_Icc_self ht, ht.2.ne⟩
  have hγ : Tendsto γ (𝓝[Ico a b] b) (𝓝 (γ b)) :=
    (h.contMDiffOn.continuousOn b hb).mono_left (nhdsWithin_mono b Ico_subset_Icc_self)
  have : (𝓝[Ico a b] b).NeBot := right_nhdsWithin_Ico_neBot hab
  have hsource : ∀ᶠ q in 𝓝 (γ b), q ∈ φ.source ∧ φ q ∈ Metric.ball (φ (γ b)) r :=
    Filter.Eventually.and (extChartAt_source_mem_nhds (γ b))
      ((continuousAt_extChartAt (γ b)).eventually_mem (Metric.ball_mem_nhds _ hr))
  obtain ⟨c, hc, ⟨hcs, hcr⟩, hcV⟩ := ((eventually_mem_nhdsWithin (a := b) (s := Ico a b)).and
    ((hγ.eventually hsource).and (hslope.eventually (hV'.mem_nhds hwV')))).exists
  rw [slope_comm, slope_def_module] at hcV
  have hv : ∀ᶠ q in 𝓝 (γ b), (b - c)⁻¹ • (φ q - φ (γ c)) ∈ V' :=
    (((continuousAt_extChartAt (γ b)).sub continuousAt_const).const_smul _).eventually_mem
      (hV'.mem_nhds hcV)
  filter_upwards [hsource, hv] with q ⟨hqs, hqr⟩ hqV
  have hrange (p : M) (hp : p ∈ φ.source) : φ p ∈ range I :=
    extChartAt_target_subset_range (γ b) (φ.map_source hp)
  obtain ⟨σ, hσ, hσc, hσb⟩ := exists_isFutureDirectedTimelikeCurveOn_of_convex (T := T)
    (x := γ b) ((convex_ball _ _).inter I.convex_range) (fun y hy ↦ (hrU hy).2) hc.2
    ⟨hcr, hrange _ hcs⟩ ⟨hqr, hrange _ hqs⟩ fun y hy ↦ hUV (mk_mem_prod (hrU hy).1 (hV'V hqV))
  exact ⟨c, hc, σ, hσ, hσc.trans (φ.left_inv hcs), hσb.trans (φ.left_inv hqs)⟩

end IsFutureDirectedTimelikeCurveOn

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
