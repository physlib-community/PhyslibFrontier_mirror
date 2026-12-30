/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeCone
/-!

# Causal cones

## i. Overview

The causal vectors at an event `x` of a spacetime with Lorentzian metric `g` form two cones, the
future and the past. Each of them is a time cone together with the null vectors on its boundary.

The causal cone `g.causalCone v` of a timelike vector `v` consists of the causal vectors `w` with
`g.inner x v w < 0`. These are the velocities of the massive particles and of the light rays
which move in the same direction of time as an observer with velocity `v`. The other causal cone
at the event is `g.causalCone (-v)`.

Two vectors `v` and `w` of a causal cone have `g.inner x v w ≤ 0`. Their scalar product is
negative unless one is a multiple of the other. A causal cone contains the sum of any two of its
vectors and every positive multiple of them, so it is convex. The closure of a time cone is its
causal cone together with the zero vector.

## ii. Key results

- `LorentzianMetric.causalCone` : the causal vectors which have a negative scalar product with a
  given vector.
- `LorentzianMetric.IsTimelike.mem_causalCone_or_mem_causalCone_neg` : every causal vector lies in
  the causal cone of a timelike vector `v` or in that of `-v`.
- `LorentzianMetric.IsTimelike.causalCone_eq_of_mem_timeCone` : every vector of a time cone has
  the same causal cone.
- `LorentzianMetric.inner_nonpos_of_mem_causalCone_of_mem_causalCone` : the scalar product of two
  vectors in the same causal cone is not positive.
- `LorentzianMetric.mem_causalCone_of_inner_neg` : a causal vector which has a negative scalar
  product with a vector of a causal cone lies in this cone.
- `LorentzianMetric.add_mem_causalCone` : a causal cone contains the sum of any two of its
  vectors.
- `LorentzianMetric.IsTimelike.closure_timeCone` : the closure of a time cone is its causal cone
  together with the zero vector.

## iii. Table of contents

- A. The causal cone of a timelike vector
- B. The two causal cones at an event
- C. A time cone and its causal cone
- D. Vectors in the same causal cone
- E. Sums of vectors in a causal cone
- F. The closure of a time cone

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (the future cone as one of the two components of the causal vectors),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, the section on
  timecones, with Lemma 29 (vectors in the same timecone, extended here to causal vectors).
  [ref: oneill1983semi]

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

## A. The causal cone of a timelike vector

-/

/-- The causal cone of a timelike vector `v`, the causal vectors whose scalar product with `v` is
negative. They are the velocities of the massive particles and of the light rays which move in the
same direction of time as an observer with velocity `v`. -/
def causalCone (v : TangentSpace I x) : Set (TangentSpace I x) :=
  {w | g.IsCausal w ∧ g.inner x v w < 0}

variable {g}

lemma mem_causalCone_iff : w ∈ g.causalCone v ↔ g.IsCausal w ∧ g.inner x v w < 0 := Iff.rfl

/-- Every vector in a causal cone is causal. -/
lemma isCausal_of_mem_causalCone (hw : w ∈ g.causalCone v) : g.IsCausal w := hw.1

/-- The scalar product of a vector with a vector in its causal cone is negative. -/
lemma inner_neg_of_mem_causalCone (hw : w ∈ g.causalCone v) : g.inner x v w < 0 := hw.2

/-- The time cone of a vector lies in its causal cone. -/
lemma timeCone_subset_causalCone : g.timeCone v ⊆ g.causalCone v :=
  fun _ hw => ⟨(isTimelike_of_mem_timeCone hw).isCausal, inner_neg_of_mem_timeCone hw⟩

/-- The vectors of a time cone are the timelike vectors of its causal cone. -/
lemma mem_timeCone_iff_isTimelike_and_mem_causalCone :
    w ∈ g.timeCone v ↔ g.IsTimelike w ∧ w ∈ g.causalCone v :=
  ⟨fun hw => ⟨isTimelike_of_mem_timeCone hw, timeCone_subset_causalCone hw⟩,
    fun hw => ⟨hw.1, inner_neg_of_mem_causalCone hw.2⟩⟩

/-- A timelike vector lies in its own causal cone. -/
lemma IsTimelike.self_mem_causalCone (hv : g.IsTimelike v) : v ∈ g.causalCone v :=
  timeCone_subset_causalCone hv.self_mem_timeCone

/-- The zero vector lies in no causal cone. -/
@[simp]
lemma zero_notMem_causalCone : (0 : TangentSpace I x) ∉ g.causalCone v :=
  fun h => not_isCausal_zero (isCausal_of_mem_causalCone h)

/-- Every positive multiple of a vector in a causal cone lies in the same causal cone. -/
lemma smul_mem_causalCone {c : ℝ} (hc : 0 < c) (hw : w ∈ g.causalCone v) :
    c • w ∈ g.causalCone v := by
  refine ⟨(isCausal_smul_iff hc.ne').mpr (isCausal_of_mem_causalCone hw), ?_⟩
  rw [g.inner_smul_right]
  exact mul_neg_of_pos_of_neg hc (inner_neg_of_mem_causalCone hw)

/-- A positive multiple of a vector has the same causal cone as the vector. -/
lemma causalCone_smul {c : ℝ} (hc : 0 < c) : g.causalCone (c • v) = g.causalCone v := by
  ext w
  rw [mem_causalCone_iff, mem_causalCone_iff, g.inner_smul_left, ← smul_eq_mul,
    smul_neg_iff_of_pos_left hc]

/-!

## B. The two causal cones at an event

-/

/-- A vector `w` lies in the causal cone of `-v` exactly when `-w` lies in the causal cone of
`v`. -/
lemma mem_causalCone_neg_iff : w ∈ g.causalCone (-v) ↔ -w ∈ g.causalCone v := by
  simp [mem_causalCone_iff]

/-- Every causal vector lies in the causal cone of a timelike vector `v` or in the causal cone of
`-v`. So every massive particle and every light ray moves either in the direction of time of an
observer or in the opposite one. -/
lemma IsTimelike.mem_causalCone_or_mem_causalCone_neg (hv : g.IsTimelike v) (hw : g.IsCausal w) :
    w ∈ g.causalCone v ∨ w ∈ g.causalCone (-v) := by
  rcases (hv.inner_ne_zero_of_isCausal hw).lt_or_gt with h | h
  · exact Or.inl ⟨hw, h⟩
  · exact Or.inr ⟨hw, by simpa using h⟩

/-- No vector lies both in the causal cone of `v` and in the causal cone of `-v`. -/
lemma disjoint_causalCone_causalCone_neg : Disjoint (g.causalCone v) (g.causalCone (-v)) := by
  refine Set.disjoint_left.mpr fun w hw hw' => ?_
  have h := inner_neg_of_mem_causalCone (mem_causalCone_neg_iff.mp hw')
  rw [map_neg, neg_lt_zero] at h
  exact lt_asymm h (inner_neg_of_mem_causalCone hw)

/-!

## C. A time cone and its causal cone

-/

/-- A vector in the time cone of a timelike vector has a negative scalar product with every vector
in the causal cone of that vector. -/
lemma inner_neg_of_mem_timeCone_of_mem_causalCone (hu : g.IsTimelike u) (hv : v ∈ g.timeCone u)
    (hw : w ∈ g.causalCone u) : g.inner x v w < 0 :=
  inner_neg_of_mem_timeCone_of_isCausal hu hv (isCausal_of_mem_causalCone hw)
    (inner_neg_of_mem_causalCone hw)

/-- Every vector `w` in the time cone of a timelike vector `v` has the same causal cone as `v`. So
all observers whose velocities lie in one time cone agree on which light rays move in their
direction of time. -/
lemma IsTimelike.causalCone_eq_of_mem_timeCone (hv : g.IsTimelike v) (hw : w ∈ g.timeCone v) :
    g.causalCone w = g.causalCone v := by
  have hw' := isTimelike_of_mem_timeCone hw
  ext z
  exact ⟨fun hz => ⟨isCausal_of_mem_causalCone hz, inner_neg_of_mem_timeCone_of_mem_causalCone hw'
      ((hv.mem_timeCone_comm hw').mp hw) hz⟩,
    fun hz => ⟨isCausal_of_mem_causalCone hz,
      inner_neg_of_mem_timeCone_of_mem_causalCone hv hw hz⟩⟩

/-- The sum of a vector in the time cone of a timelike vector and a vector in the causal cone of
that vector lies in the time cone. -/
lemma add_mem_timeCone_of_mem_timeCone_of_mem_causalCone (hu : g.IsTimelike u)
    (hv : v ∈ g.timeCone u) (hw : w ∈ g.causalCone u) : v + w ∈ g.timeCone u := by
  refine ⟨?_, ?_⟩
  · rw [isTimelike_iff, g.inner_add_add_self]
    linarith [(isTimelike_of_mem_timeCone hv).inner_self_neg,
      (isCausal_of_mem_causalCone hw).inner_self_nonpos,
      inner_neg_of_mem_timeCone_of_mem_causalCone hu hv hw]
  · rw [map_add]
    exact add_neg (inner_neg_of_mem_timeCone hv) (inner_neg_of_mem_causalCone hw)

/-!

## D. Vectors in the same causal cone

-/

/-- The scalar product of two vectors in the same causal cone is not positive. -/
lemma inner_nonpos_of_mem_causalCone_of_mem_causalCone (hu : g.IsTimelike u)
    (hv : v ∈ g.causalCone u) (hw : w ∈ g.causalCone u) : g.inner x v w ≤ 0 := by
  by_contra h
  have hz : g.inner x v w • u + (-g.inner x u w) • v ∈ g.timeCone u :=
    add_mem_timeCone_of_mem_timeCone_of_mem_causalCone hu
      (smul_mem_timeCone (not_le.mp h) hu.self_mem_timeCone)
      (smul_mem_causalCone (neg_pos.mpr (inner_neg_of_mem_causalCone hw)) hv)
  have h' := inner_neg_of_mem_timeCone_of_mem_causalCone hu hz hw
  rw [ContinuousLinearMap.map_add₂, g.inner_smul_left, g.inner_smul_left] at h'
  linarith

/-- Two vectors `v` and `w` in the same causal cone have a negative scalar product, unless `w` is
a multiple of `v`. So two light rays which move in the same direction of time along different
lines never have orthogonal velocities. -/
lemma inner_neg_of_mem_causalCone_of_mem_causalCone (hu : g.IsTimelike u)
    (hv : v ∈ g.causalCone u) (hw : w ∈ g.causalCone u) (h : ∀ c : ℝ, w ≠ c • v) :
    g.inner x v w < 0 := by
  refine (inner_nonpos_of_mem_causalCone_of_mem_causalCone hu hv hw).lt_of_ne fun h0 => ?_
  obtain ⟨c, hc⟩ := (isCausal_of_mem_causalCone hv).exists_eq_smul_of_inner_eq_zero
    (isCausal_of_mem_causalCone hw) h0
  exact h c hc

/-- A causal vector `w` which has a negative scalar product with a vector `v` in the causal cone
of a timelike vector lies in the same causal cone. -/
lemma mem_causalCone_of_inner_neg (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hw : g.IsCausal w) (hvw : g.inner x v w < 0) : w ∈ g.causalCone u := by
  refine (hu.mem_causalCone_or_mem_causalCone_neg hw).resolve_right fun hw' => ?_
  have h := inner_nonpos_of_mem_causalCone_of_mem_causalCone hu hv (mem_causalCone_neg_iff.mp hw')
  rw [map_neg] at h
  linarith

/-!

## E. Sums of vectors in a causal cone

-/

/-- The sum of two vectors in the causal cone of a timelike vector lies in the same causal
cone. -/
lemma add_mem_causalCone (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hw : w ∈ g.causalCone u) : v + w ∈ g.causalCone u := by
  have h : g.inner x u (v + w) < 0 := by
    rw [map_add]
    exact add_neg (inner_neg_of_mem_causalCone hv) (inner_neg_of_mem_causalCone hw)
  refine ⟨isCausal_iff_ne_zero_and_inner_self_nonpos.mpr ⟨fun h0 => ?_, ?_⟩, h⟩
  · rw [h0, map_zero] at h
    exact lt_irrefl 0 h
  · rw [g.inner_add_add_self]
    linarith [(isCausal_of_mem_causalCone hv).inner_self_nonpos,
      (isCausal_of_mem_causalCone hw).inner_self_nonpos,
      inner_nonpos_of_mem_causalCone_of_mem_causalCone hu hv hw]

/-- Two nonparallel lightlike displacements in one causal cone have a timelike sum. -/
lemma IsNull.isTimelike_add_of_not_exists_eq_smul (hv : g.IsNull v) (hw : g.IsNull w)
    (hu : g.IsTimelike u) (hv' : v ∈ g.causalCone u) (hw' : w ∈ g.causalCone u)
    (h : ¬ ∃ c : ℝ, w = c • v) : g.IsTimelike (v + w) := by
  have hneg := inner_neg_of_mem_causalCone_of_mem_causalCone hu hv' hw'
    (fun c hc => h ⟨c, hc⟩)
  rw [isTimelike_iff, inner_add_add_self, hv.inner_self_eq_zero, hw.inner_self_eq_zero,
    zero_add, add_zero]
  exact mul_neg_of_pos_of_neg (by norm_num) hneg

/-- The causal cone of a timelike vector is convex. -/
lemma IsTimelike.convex_causalCone (hv : g.IsTimelike v) : Convex ℝ (g.causalCone v) :=
  convex_iff_forall_pos.mpr fun _ hw _ hz _ _ ha hb _ =>
    add_mem_causalCone hv (smul_mem_causalCone ha hw) (smul_mem_causalCone hb hz)

lemma exists_pos_eq_smul_of_mem_causalCone (hv : v ∈ g.causalCone u)
    (hw : w ∈ g.causalCone u) (h : ∃ c : ℝ, w = c • v) : ∃ c : ℝ, 0 < c ∧ w = c • v := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c, ?_, rfl⟩
  have hneg := inner_neg_of_mem_causalCone hw
  rw [inner_smul_right] at hneg
  exact lt_of_not_ge fun hc => hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos hc hv.2.le)

variable {ι : Type*} {s : Finset ι} {f : ι → TangentSpace I x}

/-- Appending a causal broken path to a displacement in the same cone leaves the total
in that cone. -/
lemma add_sum_mem_causalCone (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hf : ∀ i ∈ s, f i ∈ g.causalCone u) : v + ∑ i ∈ s, f i ∈ g.causalCone u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hv
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_left_comm]
    exact add_mem_causalCone hu (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma sum_mem_causalCone (hu : g.IsTimelike u) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ∈ g.causalCone u) : ∑ i ∈ s, f i ∈ g.causalCone u := by
  classical
  obtain ⟨i, hi⟩ := hs
  rw [← Finset.add_sum_erase _ _ hi]
  exact add_sum_mem_causalCone hu (hf i hi) fun j hj => hf j (Finset.mem_of_mem_erase hj)

/-!

## F. The closure of a time cone

-/

/-- A vector `w` is zero or in the causal cone of a timelike vector `v` exactly when neither its
scalar product with itself nor its scalar product with `v` is positive. -/
lemma IsTimelike.mem_insert_zero_causalCone_iff (hv : g.IsTimelike v) :
    w ∈ insert 0 (g.causalCone v) ↔ g.inner x w w ≤ 0 ∧ g.inner x v w ≤ 0 := by
  rw [Set.mem_insert_iff]
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro (rfl | h)
    · simp
    · exact ⟨(isCausal_of_mem_causalCone h).inner_self_nonpos, (inner_neg_of_mem_causalCone h).le⟩
  · by_cases h0 : w = 0
    · exact Or.inl h0
    · have hw := isCausal_iff_ne_zero_and_inner_self_nonpos.mpr ⟨h0, h1⟩
      exact Or.inr ⟨hw, h2.lt_of_ne (hv.inner_ne_zero_of_isCausal hw)⟩

/-- The causal cone of a timelike vector together with the zero vector is closed. -/
lemma IsTimelike.isClosed_insert_zero_causalCone (hv : g.IsTimelike v) :
    IsClosed (insert 0 (g.causalCone v)) := by
  have h : insert 0 (g.causalCone v) = {w | g.inner x w w ≤ 0} ∩ {w | g.inner x v w ≤ 0} :=
    Set.ext fun _ => hv.mem_insert_zero_causalCone_iff
  rw [h]
  exact (isClosed_le (g.continuous_inner_self x) continuous_const).inter
    (isClosed_le (g.inner x v).continuous continuous_const)

/-- The closure of the time cone of a timelike vector is its causal cone together with the zero
vector. So the velocity of a light ray is a limit of velocities of massive particles which move
in the same direction of time. -/
lemma IsTimelike.closure_timeCone (hv : g.IsTimelike v) :
    closure (g.timeCone v) = insert 0 (g.causalCone v) := by
  refine Set.Subset.antisymm (closure_minimal ?_ hv.isClosed_insert_zero_causalCone) fun w hw => ?_
  · exact timeCone_subset_causalCone.trans (Set.subset_insert _ _)
  · have hmem (c : ℝ) (hc : 0 < c) : c • v + w ∈ g.timeCone v := by
      rcases hw with rfl | hw
      · rw [add_zero]
        exact smul_mem_timeCone hc hv.self_mem_timeCone
      · exact add_mem_timeCone_of_mem_timeCone_of_mem_causalCone hv
          (smul_mem_timeCone hc hv.self_mem_timeCone) hw
    have hc : Continuous fun c : ℝ => c • v + w :=
      (continuous_id.smul continuous_const).add continuous_const
    have h := hc.continuousWithinAt.mem_closure (s := Set.Ioi 0) (x := 0) (t := g.timeCone v)
      (by rw [closure_Ioi]; exact Set.self_mem_Ici) hmem
    simpa using h

end LorentzianMetric

end GeneralRelativity
