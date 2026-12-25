/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.Basic
/-!

# Timelike vectors

## i. Overview

A tangent vector `v` at an event `x` of a spacetime with Lorentzian metric `g` is timelike if
`g.inner x v v < 0`. The timelike vectors are the velocities of massive particles and of
observers.

There is a timelike vector at every event. The vectors orthogonal to the velocity `v` of an
observer are the directions of space for this observer. On them the scalar product is positive, so
the space of every observer is Euclidean.

A timelike vector `v` and any tangent vector `w` obey the reverse Cauchy-Schwarz inequality
`g.inner x v v * g.inner x w w ≤ g.inner x v w ^ 2`. It is an equality exactly when `w` is a
multiple of `v`. Two timelike vectors are never orthogonal.

## ii. Key results

- `LorentzianMetric.IsTimelike` : a tangent vector whose scalar product with itself is negative.
- `LorentzianMetric.exists_isTimelike` : there is a timelike vector at every event.
- `LorentzianMetric.IsTimelike.inner_self_pos_of_inner_eq_zero` : every nonzero vector orthogonal
  to a timelike vector has a positive scalar product with itself.
- `LorentzianMetric.IsTimelike.inner_self_mul_inner_self_le_inner_sq` : the reverse Cauchy-Schwarz
  inequality.
- `LorentzianMetric.IsTimelike.inner_self_mul_inner_self_eq_inner_sq_iff` : the reverse
  Cauchy-Schwarz inequality is an equality exactly for the multiples of the timelike vector.
- `LorentzianMetric.IsTimelike.inner_ne_zero` : two timelike vectors are never orthogonal.

## iii. Table of contents

- A. Timelike vectors
- B. The vectors orthogonal to a timelike vector
- C. The reverse Cauchy-Schwarz inequality

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (timelike vectors),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, Lemma 26 (the
  vectors orthogonal to a timelike vector) and Proposition 30 (the reverse Cauchy-Schwarz
  inequality). [ref: oneill1983semi]

-/

@[expose] public section

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

variable (g : LorentzianMetric I n M) {x : M} {v w : TangentSpace I x}

/-!

## A. Timelike vectors

-/

/-- A tangent vector is timelike if its scalar product with itself is negative. Timelike vectors
are the velocities of massive particles and of observers. -/
def IsTimelike (v : TangentSpace I x) : Prop := g.inner x v v < 0

variable {g}

lemma isTimelike_iff : g.IsTimelike v ↔ g.inner x v v < 0 := Iff.rfl

/-- The scalar product of a timelike vector with itself is negative. -/
lemma IsTimelike.inner_self_neg (hv : g.IsTimelike v) : g.inner x v v < 0 := hv

/-- The zero vector is not timelike. -/
@[simp]
lemma not_isTimelike_zero : ¬ g.IsTimelike (0 : TangentSpace I x) := by
  simp [isTimelike_iff]

/-- A timelike vector is not zero. -/
lemma IsTimelike.ne_zero (hv : g.IsTimelike v) : v ≠ 0 := by
  rintro rfl
  exact not_isTimelike_zero hv

/-- A nonzero multiple of a vector is timelike exactly when the vector is. -/
lemma isTimelike_smul_iff {c : ℝ} (hc : c ≠ 0) : g.IsTimelike (c • v) ↔ g.IsTimelike v := by
  rw [isTimelike_iff, isTimelike_iff, g.inner_smul_left, g.inner_smul_right, ← mul_assoc]
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  exact ⟨fun h => neg_of_mul_neg_right h hc2.le, mul_neg_of_pos_of_neg hc2⟩

/-- The opposite of a vector is timelike exactly when the vector is. -/
@[simp]
lemma isTimelike_neg_iff : g.IsTimelike (-v) ↔ g.IsTimelike v := by
  rw [← neg_one_smul ℝ v, isTimelike_smul_iff (by norm_num)]

variable (g) in
/-- There is a timelike vector at every event of spacetime. -/
lemma exists_isTimelike (x : M) : ∃ v : TangentSpace I x, g.IsTimelike v := by
  obtain ⟨u, hu, -⟩ := g.exists_inner_self_neg x
  exact ⟨u, hu⟩

/-!

## B. The vectors orthogonal to a timelike vector

-/

/-- Every nonzero vector `w` orthogonal to a timelike vector `v` has a positive scalar product with
itself. So the directions of space of an observer with velocity `v` form a Euclidean space. -/
lemma IsTimelike.inner_self_pos_of_inner_eq_zero (hv : g.IsTimelike v)
    (hvw : g.inner x v w = 0) (hw : w ≠ 0) : 0 < g.inner x w w := by
  obtain ⟨u, -, hu⟩ := g.exists_inner_self_neg x
  by_contra hww
  set z : TangentSpace I x := g.inner x u w • v - g.inner x u v • w with hz
  have huz : g.inner x u z = 0 := by
    simp only [hz, map_sub, g.inner_smul_right]
    ring
  have hzz : g.inner x z z =
      g.inner x u w ^ 2 * g.inner x v v + g.inner x u v ^ 2 * g.inner x w w := by
    simp only [hz, g.inner_sub_sub_self, g.inner_smul_left, g.inner_smul_right, hvw]
    ring
  have hz0 : z = 0 := by
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g.inner x u w)) hv.inner_self_neg.le
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g.inner x u v)) (not_lt.mp hww)
    linarith [hu z huz h]
  have huw : g.inner x u w = 0 := by
    have h := congrArg (g.inner x v) hz0
    simp only [hz, map_sub, g.inner_smul_right, hvw, mul_zero, sub_zero, map_zero,
      mul_eq_zero] at h
    exact h.resolve_right hv.inner_self_neg.ne
  have huv : g.inner x u v = 0 := by
    rw [hz, huw, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at hz0
    exact hz0.resolve_right hw
  exact (hu v huv hv.ne_zero).not_gt hv.inner_self_neg

/-- Two timelike vectors are never orthogonal. -/
lemma IsTimelike.inner_ne_zero (hv : g.IsTimelike v) (hw : g.IsTimelike w) :
    g.inner x v w ≠ 0 :=
  fun h => (hv.inner_self_pos_of_inner_eq_zero h hw.ne_zero).not_gt hw.inner_self_neg

/-!

## C. The reverse Cauchy-Schwarz inequality

-/

/-- The reverse Cauchy-Schwarz inequality is strict for a timelike vector `v` and a vector `w`
which is not a multiple of `v`. -/
lemma IsTimelike.inner_self_mul_inner_self_lt_inner_sq (hv : g.IsTimelike v)
    (hw : ∀ c : ℝ, w ≠ c • v) : g.inner x v v * g.inner x w w < g.inner x v w ^ 2 := by
  have hvv := hv.inner_self_neg
  have hne := hvv.ne
  set z : TangentSpace I x := w - (g.inner x v w / g.inner x v v) • v with hz
  have hvz : g.inner x v z = 0 := by
    simp only [hz, map_sub, g.inner_smul_right]
    field_simp
    ring
  have hzz : g.inner x z z = g.inner x w w - g.inner x v w ^ 2 / g.inner x v v := by
    simp only [hz, g.inner_sub_sub_self, g.inner_smul_left, g.inner_smul_right,
      g.inner_comm w v]
    field_simp
    ring
  have hpos := hv.inner_self_pos_of_inner_eq_zero hvz (sub_ne_zero.mpr (hw _))
  rw [hzz] at hpos
  have h := mul_neg_of_neg_of_pos hvv hpos
  rw [mul_sub, mul_div_cancel₀ _ hvv.ne] at h
  linarith

/-- A timelike vector `v` and any tangent vector `w` satisfy the reverse Cauchy-Schwarz inequality
`g.inner x v v * g.inner x w w ≤ g.inner x v w ^ 2`. -/
lemma IsTimelike.inner_self_mul_inner_self_le_inner_sq (hv : g.IsTimelike v)
    (w : TangentSpace I x) : g.inner x v v * g.inner x w w ≤ g.inner x v w ^ 2 := by
  by_cases h : ∃ c : ℝ, w = c • v
  · obtain ⟨c, rfl⟩ := h
    simp only [g.inner_smul_left, g.inner_smul_right]
    exact le_of_eq (by ring)
  · exact (hv.inner_self_mul_inner_self_lt_inner_sq (not_exists.mp h)).le

/-- The reverse Cauchy-Schwarz inequality for a timelike vector `v` and a tangent vector `w` is an
equality exactly when `w` is a multiple of `v`. -/
lemma IsTimelike.inner_self_mul_inner_self_eq_inner_sq_iff (hv : g.IsTimelike v) :
    g.inner x v v * g.inner x w w = g.inner x v w ^ 2 ↔ ∃ c : ℝ, w = c • v := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hc
    exact (hv.inner_self_mul_inner_self_lt_inner_sq (not_exists.mp hc)).ne h
  · rintro ⟨c, rfl⟩
    simp only [g.inner_smul_left, g.inner_smul_right]
    ring

end LorentzianMetric

end GeneralRelativity
