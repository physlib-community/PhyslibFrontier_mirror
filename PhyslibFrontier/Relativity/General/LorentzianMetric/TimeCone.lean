/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.IsSpacelike
/-!

# Time cones

## i. Overview

The timelike vectors at an event `x` of a spacetime with Lorentzian metric `g` form two cones, the
future and the past. The metric alone does not say which of the two is the future. That choice is
a time orientation.

The time cone `g.timeCone v` of a timelike vector `v` is the cone which contains `v`. It consists
of the timelike vectors `w` with `g.inner x v w < 0`. These are the velocities of the massive
particles which move in the same direction of time as an observer with velocity `v`. The other
cone at the event is `g.timeCone (-v)`.

Two timelike vectors lie in the same time cone exactly when their scalar product is negative. So
every vector of a time cone has this cone as its own time cone. A time cone contains the sum of
any two of its vectors and every positive multiple of them. It is convex and open.

## ii. Key results

- `LorentzianMetric.timeCone` : the timelike vectors which have a negative scalar product with a
  given vector.
- `LorentzianMetric.IsTimelike.mem_timeCone_or_mem_timeCone_neg` : every timelike vector lies in
  the time cone of a timelike vector `v` or in that of `-v`.
- `LorentzianMetric.inner_neg_of_mem_timeCone_of_mem_timeCone` : two vectors in the same time cone
  have a negative scalar product.
- `LorentzianMetric.IsTimelike.inner_neg_iff_mem_timeCone_iff` : two timelike vectors have a
  negative scalar product exactly when they lie in the same time cone.
- `LorentzianMetric.IsTimelike.timeCone_eq_of_mem_timeCone` : every vector of a time cone has this
  cone as its time cone.
- `LorentzianMetric.IsTimelike.convex_timeCone` : a time cone is convex.
- `LorentzianMetric.isOpen_timeCone` : a time cone is open.

## iii. Table of contents

- A. The time cone of a timelike vector
- B. The two time cones at an event
- C. Vectors in the same time cone
- D. Sums and multiples of vectors in a time cone

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (the future cone of a time orientation),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, the section on
  timecones, with Lemma 29 (vectors in the same timecone). [ref: oneill1983semi]

-/

@[expose] public section

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

variable (g : LorentzianMetric I n M) {x : M} {u v w : TangentSpace I x}

/-!

## A. The time cone of a timelike vector

-/

/-- The time cone of a timelike vector `v`, the timelike vectors whose scalar product with `v` is
negative. They are the velocities of the massive particles which move in the same direction of
time as an observer with velocity `v`. -/
def timeCone (v : TangentSpace I x) : Set (TangentSpace I x) :=
  {w | g.IsTimelike w ∧ g.inner x v w < 0}

variable {g}

lemma mem_timeCone_iff : w ∈ g.timeCone v ↔ g.IsTimelike w ∧ g.inner x v w < 0 := Iff.rfl

/-- Every vector in a time cone is timelike. -/
lemma isTimelike_of_mem_timeCone (hw : w ∈ g.timeCone v) : g.IsTimelike w := hw.1

/-- The scalar product of a vector with a vector in its time cone is negative. -/
lemma inner_neg_of_mem_timeCone (hw : w ∈ g.timeCone v) : g.inner x v w < 0 := hw.2

/-- A timelike vector lies in its own time cone. -/
lemma IsTimelike.self_mem_timeCone (hv : g.IsTimelike v) : v ∈ g.timeCone v := ⟨hv, hv⟩

/-- The zero vector lies in no time cone. -/
@[simp]
lemma zero_notMem_timeCone : (0 : TangentSpace I x) ∉ g.timeCone v :=
  fun h => not_isTimelike_zero (isTimelike_of_mem_timeCone h)

/-- A timelike vector `w` lies in the time cone of a timelike vector `v` exactly when `v` lies in
the time cone of `w`. -/
lemma IsTimelike.mem_timeCone_comm (hv : g.IsTimelike v) (hw : g.IsTimelike w) :
    w ∈ g.timeCone v ↔ v ∈ g.timeCone w := by
  rw [mem_timeCone_iff, mem_timeCone_iff, g.inner_comm w v, and_iff_right hw, and_iff_right hv]

/-- A time cone is open, so a small change of the velocity of a massive particle does not change
its direction of time. -/
lemma isOpen_timeCone : IsOpen (g.timeCone v) :=
  (isOpen_lt (g.continuous_inner_self x) continuous_const).inter
    (isOpen_lt (g.inner x v).continuous continuous_const)

/-!

## B. The two time cones at an event

-/

/-- A vector `w` lies in the time cone of `-v` exactly when `-w` lies in the time cone of `v`. -/
lemma mem_timeCone_neg_iff : w ∈ g.timeCone (-v) ↔ -w ∈ g.timeCone v := by
  simp [mem_timeCone_iff]

/-- Every timelike vector lies in the time cone of a timelike vector `v` or in the time cone of
`-v`. So there are at most two time cones at each event. -/
lemma IsTimelike.mem_timeCone_or_mem_timeCone_neg (hv : g.IsTimelike v) (hw : g.IsTimelike w) :
    w ∈ g.timeCone v ∨ w ∈ g.timeCone (-v) := by
  rcases (hv.inner_ne_zero hw).lt_or_gt with h | h
  · exact Or.inl ⟨hw, h⟩
  · exact Or.inr ⟨hw, by simpa using h⟩

/-- No vector lies both in the time cone of `v` and in the time cone of `-v`. -/
lemma disjoint_timeCone_timeCone_neg : Disjoint (g.timeCone v) (g.timeCone (-v)) := by
  refine Set.disjoint_left.mpr fun w hw hw' => ?_
  have h := inner_neg_of_mem_timeCone (mem_timeCone_neg_iff.mp hw')
  rw [map_neg, neg_lt_zero] at h
  exact lt_asymm h (inner_neg_of_mem_timeCone hw)

/-!

## C. Vectors in the same time cone

-/

/-- A vector `v` in the time cone of a timelike vector `u` has a negative scalar product with
every causal vector `w` which has a negative scalar product with `u`. So a massive particle and a
light ray which both move in the direction of time of an observer never have orthogonal
velocities. -/
lemma inner_neg_of_mem_timeCone_of_isCausal (hu : g.IsTimelike u) (hv : v ∈ g.timeCone u)
    (hw : g.IsCausal w) (huw : g.inner x u w < 0) : g.inner x v w < 0 := by
  obtain ⟨hv, huv⟩ := hv
  set z : TangentSpace I x := g.inner x u w • v - g.inner x u v • w with hz
  have huz : g.inner x u z = 0 := by
    simp only [hz, map_sub, g.inner_smul_right]
    ring
  have hzz : g.inner x z z = g.inner x u w ^ 2 * g.inner x v v
      - 2 * (g.inner x u w * g.inner x u v * g.inner x v w)
      + g.inner x u v ^ 2 * g.inner x w w := by
    simp only [hz, g.inner_sub_sub_self, g.inner_smul_left, g.inner_smul_right]
    ring
  have h0 := (hu.isSpacelike_of_inner_eq_zero huz).inner_self_nonneg
  have h1 := mul_neg_of_pos_of_neg (pow_pos (neg_pos.mpr huw) 2) hv.inner_self_neg
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g.inner x u v)) hw.inner_self_nonpos
  by_contra h
  have h3 := mul_nonneg (mul_pos_of_neg_of_neg huw huv).le (not_lt.mp h)
  rw [neg_sq] at h1
  linarith

/-- Two vectors in the same time cone have a negative scalar product. -/
lemma inner_neg_of_mem_timeCone_of_mem_timeCone (hu : g.IsTimelike u) (hv : v ∈ g.timeCone u)
    (hw : w ∈ g.timeCone u) : g.inner x v w < 0 :=
  inner_neg_of_mem_timeCone_of_isCausal hu hv (isTimelike_of_mem_timeCone hw).isCausal
    (inner_neg_of_mem_timeCone hw)

/-- Every vector `w` in the time cone of a timelike vector `v` has the same time cone as `v`. So
all observers whose velocities lie in one time cone agree on the direction of time. -/
lemma IsTimelike.timeCone_eq_of_mem_timeCone (hv : g.IsTimelike v) (hw : w ∈ g.timeCone v) :
    g.timeCone w = g.timeCone v := by
  have hw' := isTimelike_of_mem_timeCone hw
  ext z
  refine ⟨fun hz => ⟨isTimelike_of_mem_timeCone hz, ?_⟩, fun hz => ⟨isTimelike_of_mem_timeCone hz,
    inner_neg_of_mem_timeCone_of_mem_timeCone hv hw hz⟩⟩
  exact inner_neg_of_mem_timeCone_of_mem_timeCone hw' ((hv.mem_timeCone_comm hw').mp hw) hz

/-- Two timelike vectors `v` and `w` have a negative scalar product exactly when both or neither
of them lie in the time cone of a timelike vector `u`. So their scalar product is negative exactly
when they lie in the same time cone. -/
lemma IsTimelike.inner_neg_iff_mem_timeCone_iff (hu : g.IsTimelike u) (hv : g.IsTimelike v)
    (hw : g.IsTimelike w) : g.inner x v w < 0 ↔ (v ∈ g.timeCone u ↔ w ∈ g.timeCone u) := by
  refine ⟨fun h => ⟨fun hv' => ?_, fun hw' => ?_⟩, fun h => ?_⟩
  · rw [← hu.timeCone_eq_of_mem_timeCone hv']
    exact ⟨hw, h⟩
  · rw [← hu.timeCone_eq_of_mem_timeCone hw']
    exact ⟨hv, by rwa [g.inner_comm]⟩
  · by_cases hv' : v ∈ g.timeCone u
    · exact inner_neg_of_mem_timeCone_of_mem_timeCone hu hv' (h.mp hv')
    · exact inner_neg_of_mem_timeCone_of_mem_timeCone (isTimelike_neg_iff.mpr hu)
        ((hu.mem_timeCone_or_mem_timeCone_neg hv).resolve_left hv')
        ((hu.mem_timeCone_or_mem_timeCone_neg hw).resolve_left (mt h.mpr hv'))

/-!

## D. Sums and multiples of vectors in a time cone

-/

/-- Every positive multiple of a vector in a time cone lies in the same time cone. -/
lemma smul_mem_timeCone {c : ℝ} (hc : 0 < c) (hw : w ∈ g.timeCone v) : c • w ∈ g.timeCone v := by
  refine ⟨(isTimelike_smul_iff hc.ne').mpr (isTimelike_of_mem_timeCone hw), ?_⟩
  rw [g.inner_smul_right]
  exact mul_neg_of_pos_of_neg hc (inner_neg_of_mem_timeCone hw)

/-- A positive multiple of a vector has the same time cone as the vector. -/
lemma timeCone_smul {c : ℝ} (hc : 0 < c) : g.timeCone (c • v) = g.timeCone v := by
  ext w
  rw [mem_timeCone_iff, mem_timeCone_iff, g.inner_smul_left, ← smul_eq_mul,
    smul_neg_iff_of_pos_left hc]

/-- The sum of two vectors in the time cone of a timelike vector lies in the same time cone. -/
lemma add_mem_timeCone (hu : g.IsTimelike u) (hv : v ∈ g.timeCone u) (hw : w ∈ g.timeCone u) :
    v + w ∈ g.timeCone u := by
  refine ⟨?_, ?_⟩
  · rw [isTimelike_iff, g.inner_add_add_self]
    linarith [(isTimelike_of_mem_timeCone hv).inner_self_neg,
      (isTimelike_of_mem_timeCone hw).inner_self_neg,
      inner_neg_of_mem_timeCone_of_mem_timeCone hu hv hw]
  · rw [map_add]
    exact add_neg (inner_neg_of_mem_timeCone hv) (inner_neg_of_mem_timeCone hw)

/-- The time cone of a timelike vector is convex. -/
lemma IsTimelike.convex_timeCone (hv : g.IsTimelike v) : Convex ℝ (g.timeCone v) :=
  convex_iff_forall_pos.mpr fun _ hw _ hz _ _ ha hb _ =>
    add_mem_timeCone hv (smul_mem_timeCone ha hw) (smul_mem_timeCone hb hz)

end LorentzianMetric

end GeneralRelativity
