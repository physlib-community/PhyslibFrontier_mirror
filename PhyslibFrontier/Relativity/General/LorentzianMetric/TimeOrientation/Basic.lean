/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibFrontier.Relativity.General.LorentzianMetric.CausalCone
/-!

# Time orientations

## i. Overview

At each event of a spacetime the causal vectors form two cones. A time orientation says which of
them is the future, and it does so continuously from event to event. It is given by a continuous
timelike vector field `T`, the velocity field of a family of observers. A causal vector `v` at the
event `x` is future-directed if `g.inner x (T x) v < 0`, so if it lies in the causal cone of
`T x`. It is past-directed if `-v` is future-directed. A spacetime is a manifold with a Lorentzian
metric and a time orientation.

Every causal vector is future-directed or past-directed, never both. The future-directed vectors
are closed under sums and positive multiples. Two future-directed vectors have a scalar product
which is not positive. It is negative if one of them is timelike, or if they are not proportional.
A causal vector is future-directed exactly when it has a negative scalar product with one
future-directed timelike vector. So every observer whose velocity is future-directed agrees on the
future.

The future-directed timelike vectors form an open set of the tangent bundle. So a small enough
change of the event and of the velocity keeps an observer moving to the future. This is the fact
behind the openness of the chronological future of an event.

Reversing the vector field gives the reverse time orientation, whose future is the past. On a
connected spacetime there are only these two choices of the future. The vector field of any other
time orientation is future-directed everywhere or past-directed everywhere, so it has the same
future-directed vectors as the first or as its reverse.

Steinbauer takes the timelike vector field to be smooth. Here it is only continuous, as in the
low regularity extensions of the singularity theorems. A smooth vector field is in particular
continuous.

## ii. Key results

- `LorentzianMetric.TimeOrientation` : a continuous timelike vector field, which chooses the
  future at every event.
- `LorentzianMetric.TimeOrientation.IsFutureDirected` : a causal vector which points to the
  future.
- `LorentzianMetric.TimeOrientation.IsPastDirected` : a causal vector which points to the past.
- `LorentzianMetric.TimeOrientation.isFutureDirected_or_isPastDirected` : every causal vector is
  future-directed or past-directed.
- `LorentzianMetric.TimeOrientation.isOpen_setOf_isTimelike_and_isFutureDirected` : the
  future-directed timelike vectors form an open subset of the tangent bundle.
- `LorentzianMetric.TimeOrientation.eventually_isTimelike_and_isFutureDirected_extChartAt_symm` :
  in a coordinate chart, velocities close to a future-directed timelike one stay future-directed and
  timelike at nearby positions.
- `LorentzianMetric.TimeOrientation.IsFutureDirected.inner_nonpos` : two future-directed vectors
  have a scalar product which is not positive.
- `LorentzianMetric.TimeOrientation.isFutureDirected_iff_inner_neg` : a causal vector is
  future-directed exactly when it has a negative scalar product with a future-directed timelike
  vector.
- `LorentzianMetric.TimeOrientation.isFutureDirected_iff_or_isFutureDirected_iff_neg` : on a
  connected spacetime every time orientation has the same future as `T` or as its reverse `-T`.

## iii. Table of contents

- A. Time orientations
- B. Future-directed and past-directed vectors
- C. Sums and multiples of future-directed vectors
- D. Scalar products of future-directed vectors
- E. The two futures of a connected spacetime

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (time orientations and the definition of a spacetime),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, the section on
  time-orientability (time orientations given by a timelike vector field, and the two possible
  futures of a connected Lorentzian manifold). [ref: oneill1983semi]

-/

@[expose] public section

open Bundle Filter

open scoped Manifold ContDiff Topology

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

variable {g : LorentzianMetric I n M}

/-!

## A. Time orientations

-/

variable (g) in
/-- A time orientation of a spacetime with Lorentzian metric `g`. It is a continuous timelike
vector field, the velocity field of a family of observers, and its causal cone at each event is
the future. -/
structure TimeOrientation where
  /-- The timelike vector at each event which points to the future. -/
  toFun (x : M) : TangentSpace I x
  /-- The vector field is continuous. -/
  continuous : Continuous fun x ↦ (⟨x, toFun x⟩ : TangentBundle I M)
  /-- The vector field is timelike at every event. -/
  isTimelike (x : M) : g.IsTimelike (toFun x)

namespace TimeOrientation

attribute [coe] toFun

instance : CoeFun g.TimeOrientation fun _ ↦ (x : M) → TangentSpace I x := ⟨toFun⟩

/-- The reverse time orientation, given by the opposite vector field. Its future is the past of
the original time orientation. -/
noncomputable instance : Neg g.TimeOrientation where
  neg T := ⟨fun x ↦ -T x, by
    have h : ContMDiff I I.tangent 0 fun x ↦ (⟨x, T x⟩ : TangentBundle I M) :=
      contMDiff_zero_iff.mpr T.continuous
    exact contMDiff_zero_iff.mp h.neg_section,
    fun x ↦ isTimelike_neg_iff.mpr (T.isTimelike x)⟩

variable (T : g.TimeOrientation) {x : M} {v w : TangentSpace I x}

@[simp]
lemma neg_apply (x : M) : (-T) x = -T x := rfl

/-- Two time orientations with the same vector field are equal. -/
@[ext]
lemma ext {T T' : g.TimeOrientation} (h : ∀ x, T x = T' x) : T = T' := by
  cases T
  cases T'
  congr
  exact funext h

/-- Reversing a time orientation twice gives back the original time orientation. -/
noncomputable instance : InvolutiveNeg g.TimeOrientation where
  neg_neg T := by
    ext x
    simp

/-!

## B. Future-directed and past-directed vectors

-/

/-- A causal vector is future-directed if it lies in the causal cone of the vector field of the
time orientation. It is the velocity of a massive particle or a light ray which moves to the
future. -/
def IsFutureDirected (v : TangentSpace I x) : Prop := v ∈ g.causalCone (T x)

/-- A causal vector is past-directed if its opposite is future-directed. -/
def IsPastDirected (v : TangentSpace I x) : Prop := T.IsFutureDirected (-v)

variable {T}

lemma isFutureDirected_iff : T.IsFutureDirected v ↔ g.IsCausal v ∧ g.inner x (T x) v < 0 :=
  Iff.rfl

/-- A future-directed vector is causal. -/
lemma IsFutureDirected.isCausal (hv : T.IsFutureDirected v) : g.IsCausal v := hv.1

/-- A future-directed vector is not zero. -/
lemma IsFutureDirected.ne_zero (hv : T.IsFutureDirected v) : v ≠ 0 := hv.isCausal.ne_zero

/-- A future-directed vector has a negative scalar product with the vector field of the time
orientation. -/
lemma IsFutureDirected.inner_apply_neg (hv : T.IsFutureDirected v) : g.inner x (T x) v < 0 := hv.2

variable (T) in
/-- The vector field of a time orientation is future-directed at every event. -/
lemma isFutureDirected_apply (x : M) : T.IsFutureDirected (T x) :=
  (T.isTimelike x).self_mem_causalCone

/-- A vector is timelike and future-directed exactly when it lies in the time cone of the vector
field of the time orientation. -/
lemma isTimelike_and_isFutureDirected_iff :
    g.IsTimelike v ∧ T.IsFutureDirected v ↔ v ∈ g.timeCone (T x) :=
  mem_timeCone_iff_isTimelike_and_mem_causalCone.symm

lemma isPastDirected_iff : T.IsPastDirected v ↔ g.IsCausal v ∧ 0 < g.inner x (T x) v := by
  rw [IsPastDirected, isFutureDirected_iff, isCausal_neg_iff, map_neg, neg_lt_zero]

/-- A past-directed vector is causal. -/
lemma IsPastDirected.isCausal (hv : T.IsPastDirected v) : g.IsCausal v :=
  (isPastDirected_iff.mp hv).1

/-- The opposite of a vector is future-directed exactly when the vector is past-directed. -/
lemma isFutureDirected_neg_iff : T.IsFutureDirected (-v) ↔ T.IsPastDirected v := Iff.rfl

/-- The opposite of a vector is past-directed exactly when the vector is future-directed. -/
lemma isPastDirected_neg_iff : T.IsPastDirected (-v) ↔ T.IsFutureDirected v := by
  rw [IsPastDirected, neg_neg]

/-- A vector is future-directed for the reverse time orientation exactly when it is past-directed
for the original one. -/
lemma neg_isFutureDirected_iff : (-T).IsFutureDirected v ↔ T.IsPastDirected v := by
  rw [IsFutureDirected, neg_apply, mem_causalCone_neg_iff]
  rfl

/-- Every causal vector is future-directed or past-directed. So every massive particle and every
light ray moves either to the future or to the past. -/
lemma isFutureDirected_or_isPastDirected (hv : g.IsCausal v) :
    T.IsFutureDirected v ∨ T.IsPastDirected v := by
  rw [← neg_isFutureDirected_iff, IsFutureDirected, IsFutureDirected, neg_apply]
  exact (T.isTimelike x).mem_causalCone_or_mem_causalCone_neg hv

/-- No vector is both future-directed and past-directed. -/
lemma IsFutureDirected.not_isPastDirected (hv : T.IsFutureDirected v) : ¬ T.IsPastDirected v :=
  fun hv' => (isPastDirected_iff.mp hv').2.not_gt hv.inner_apply_neg

variable (T) in
/-- The future-directed timelike vectors form an open subset of the tangent bundle. So a small
change of the event and of the velocity keeps an observer moving to the future. -/
lemma isOpen_setOf_isTimelike_and_isFutureDirected :
    IsOpen {v : TangentBundle I M | g.IsTimelike v.2 ∧ T.IsFutureDirected v.2} := by
  have h : {v : TangentBundle I M | g.IsTimelike v.2 ∧ T.IsFutureDirected v.2} =
      {v | g.inner v.1 v.2 v.2 < 0} ∩ {v | g.inner v.1 (T v.1) v.2 < 0} :=
    Set.ext fun v ↦ isTimelike_and_isFutureDirected_iff.trans Iff.rfl
  rw [h]
  have hv : Continuous fun v : TangentBundle I M ↦ (⟨v.1, v.2⟩ : TangentBundle I M) :=
    continuous_id
  have hT : Continuous fun v : TangentBundle I M ↦ (⟨v.1, T v.1⟩ : TangentBundle I M) :=
    T.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I))
  exact (isOpen_lt (g.continuous_inner_along hv hv) continuous_const).inter
    (isOpen_lt (g.continuous_inner_along hT hv) continuous_const)

variable (T) in
/-- In the coordinate chart at an event `x`, positions close to `x` and velocities close to a
future-directed timelike velocity `w` at `x` give future-directed timelike tangent vectors. -/
lemma eventually_isTimelike_and_isFutureDirected_extChartAt_symm (x : M) {w : E}
    (hw : g.IsTimelike (x := x) w) (hw' : T.IsFutureDirected (x := x) w) :
    ∀ᶠ z in 𝓝[(extChartAt I x).target] (extChartAt I x x) ×ˢ 𝓝 w,
      g.IsTimelike
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target z.1 z.2) ∧
        T.IsFutureDirected
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target z.1 z.2) := by
  set φ := extChartAt I x
  set e := trivializationAt E (TangentSpace I) x
  have hD (y : E) (hy : y ∈ φ.target) (u : E) : e.symm (φ.symm y) u =
      mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target y u := by
    have hs : φ.symm y ∈ (chartAt H x).source := by
      simpa only [φ, extChartAt_source] using φ.map_target hy
    rw [← e.symmL_apply (R := ℝ) (by simpa [e] using hs),
      TangentBundle.symmL_trivializationAt hs, φ.right_inv hy,
      mfderivWithin_subset (extChartAt_target_subset_range x)
        (uniqueDiffOn_extChartAt_target x y hy).uniqueMDiffWithinAt
        (mdifferentiableWithinAt_extChartAt_symm hy)]
    rfl
  have hmem : φ x ∈ φ.target := mem_extChartAt_target x
  have hx : e.symm x w = w := by
    have h := hD (φ x) hmem w
    rw [mfderivWithin_subset (extChartAt_target_subset_range x)
      (uniqueDiffOn_extChartAt_target x _ hmem).uniqueMDiffWithinAt
      (mdifferentiableWithinAt_extChartAt_symm hmem), mfderivWithin_range_extChartAt_symm,
      extChartAt_to_inv] at h
    exact h
  have he : ContinuousAt (fun z : M × E ↦ (⟨z.1, e.symm z.1 z.2⟩ : TangentBundle I M)) (x, w) :=
    e.continuousOn_symm.continuousAt (prod_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)) univ_mem)
  have hφ : Tendsto φ.symm (𝓝[φ.target] (φ x)) (𝓝 x) := by
    simpa only [ContinuousWithinAt, φ, extChartAt_to_inv] using
      (continuousOn_extChartAt_symm (I := I) x) _ hmem
  have hO : ∀ᶠ z in 𝓝 (x, w), g.IsTimelike (e.symm z.1 z.2) ∧ T.IsFutureDirected (e.symm z.1 z.2) :=
    he.eventually_mem (T.isOpen_setOf_isTimelike_and_isFutureDirected.mem_nhds
      (show g.IsTimelike (e.symm x w) ∧ T.IsFutureDirected (e.symm x w) by
        rw [hx]
        exact ⟨hw, hw'⟩))
  rw [nhds_prod_eq] at hO
  filter_upwards [(hφ.prodMap tendsto_id).eventually hO,
    prod_mem_prod self_mem_nhdsWithin univ_mem] with z hz hzt
  rw [Prod.map_fst, Prod.map_snd, hD z.1 hzt.1] at hz
  exact hz

/-!

## C. Sums and multiples of future-directed vectors

-/

/-- A positive multiple of a future-directed vector is future-directed. -/
lemma IsFutureDirected.smul {c : ℝ} (hc : 0 < c) (hv : T.IsFutureDirected v) :
    T.IsFutureDirected (c • v) :=
  smul_mem_causalCone hc hv

/-- The sum of two future-directed vectors is future-directed. So the total momentum of a system
of particles which all move to the future also points to the future. -/
lemma IsFutureDirected.add (hv : T.IsFutureDirected v) (hw : T.IsFutureDirected w) :
    T.IsFutureDirected (v + w) :=
  add_mem_causalCone (T.isTimelike x) hv hw

variable (T x) in
/-- The future-directed vectors at an event form a convex set. -/
lemma convex_setOf_isFutureDirected :
    Convex ℝ {v : TangentSpace I x | T.IsFutureDirected v} :=
  (T.isTimelike x).convex_causalCone

/-!

## D. Scalar products of future-directed vectors

-/

/-- Two future-directed vectors have a scalar product which is not positive. -/
lemma IsFutureDirected.inner_nonpos (hv : T.IsFutureDirected v) (hw : T.IsFutureDirected w) :
    g.inner x v w ≤ 0 :=
  inner_nonpos_of_mem_causalCone_of_mem_causalCone (T.isTimelike x) hv hw

/-- A future-directed timelike vector has a negative scalar product with every future-directed
vector. -/
lemma IsFutureDirected.inner_neg_of_isTimelike (hv : T.IsFutureDirected v) (hv' : g.IsTimelike v)
    (hw : T.IsFutureDirected w) : g.inner x v w < 0 :=
  inner_neg_of_mem_timeCone_of_mem_causalCone (T.isTimelike x)
    (isTimelike_and_isFutureDirected_iff.mp ⟨hv', hv⟩) hw

/-- Two future-directed vectors `v` and `w` have a negative scalar product, unless `w` is a
multiple of `v`. -/
lemma IsFutureDirected.inner_neg (hv : T.IsFutureDirected v) (hw : T.IsFutureDirected w)
    (h : ∀ c : ℝ, w ≠ c • v) : g.inner x v w < 0 :=
  inner_neg_of_mem_causalCone_of_mem_causalCone (T.isTimelike x) hv hw h

/-- A causal vector which has a negative scalar product with a future-directed vector is
future-directed. -/
lemma IsFutureDirected.isFutureDirected_of_inner_neg (hv : T.IsFutureDirected v)
    (hw : g.IsCausal w) (hvw : g.inner x v w < 0) : T.IsFutureDirected w :=
  mem_causalCone_of_inner_neg (T.isTimelike x) hv hw hvw

/-- A causal vector `w` is future-directed exactly when it has a negative scalar product with a
future-directed timelike vector `v`. So an observer whose velocity is future-directed can tell
the future from the past by the sign of this scalar product. -/
lemma isFutureDirected_iff_inner_neg (hv : T.IsFutureDirected v) (hv' : g.IsTimelike v)
    (hw : g.IsCausal w) : T.IsFutureDirected w ↔ g.inner x v w < 0 :=
  ⟨hv.inner_neg_of_isTimelike hv', hv.isFutureDirected_of_inner_neg hw⟩

/-!

## E. The two futures of a connected spacetime

-/

/-- If the vector field of a time orientation `T'` is future-directed for a time orientation `T`
at an event, then the two time orientations have the same future-directed vectors there. -/
lemma isFutureDirected_iff_of_isFutureDirected_apply {T' : g.TimeOrientation}
    (h : T.IsFutureDirected (T' x)) : T'.IsFutureDirected v ↔ T.IsFutureDirected v := by
  have h' := isTimelike_and_isFutureDirected_iff.mp ⟨T'.isTimelike x, h⟩
  rw [IsFutureDirected, IsFutureDirected, (T.isTimelike x).causalCone_eq_of_mem_timeCone h']

variable [PreconnectedSpace M]

variable (T) in
/-- On a connected spacetime the vector field of a time orientation `T'` is future-directed for a
time orientation `T` at every event, or past-directed at every event. -/
lemma forall_isFutureDirected_or_forall_isPastDirected (T' : g.TimeOrientation) :
    (∀ x, T.IsFutureDirected (T' x)) ∨ (∀ x, T.IsPastDirected (T' x)) := by
  set f : M → ℝ := fun x ↦ g.inner x (T x) (T' x)
  have hf : Continuous f := g.continuous_inner T.continuous T'.continuous
  have hf0 (x : M) : f x ≠ 0 := (T.isTimelike x).inner_ne_zero (T'.isTimelike x)
  by_cases h : ∀ x, f x < 0
  · exact Or.inl fun x ↦ ⟨(T'.isTimelike x).isCausal, h x⟩
  refine Or.inr fun x ↦ isPastDirected_iff.mpr ⟨(T'.isTimelike x).isCausal, ?_⟩
  by_contra hx
  obtain ⟨a, ha⟩ := not_forall.mp h
  obtain ⟨c, hc⟩ := intermediate_value_univ x a hf ⟨not_lt.mp hx, not_lt.mp ha⟩
  exact hf0 c hc

variable (T) in
/-- On a connected spacetime every time orientation `T'` has the same future-directed vectors as
a time orientation `T` or as its reverse `-T`. So the time orientations of a connected spacetime
choose one of only two futures. -/
lemma isFutureDirected_iff_or_isFutureDirected_iff_neg (T' : g.TimeOrientation) :
    (∀ (x : M) (v : TangentSpace I x), T'.IsFutureDirected v ↔ T.IsFutureDirected v) ∨
      (∀ (x : M) (v : TangentSpace I x), T'.IsFutureDirected v ↔ (-T).IsFutureDirected v) := by
  rcases T.forall_isFutureDirected_or_forall_isPastDirected T' with h | h
  · exact Or.inl fun x _ ↦ isFutureDirected_iff_of_isFutureDirected_apply (h x)
  · exact Or.inr fun x _ ↦
      isFutureDirected_iff_of_isFutureDirected_apply (neg_isFutureDirected_iff.mpr (h x))

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
