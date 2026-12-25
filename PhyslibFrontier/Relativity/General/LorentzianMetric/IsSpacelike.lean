/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.IsCausal
/-!

# Spacelike vectors

## i. Overview

A tangent vector `v` at an event `x` of a spacetime with Lorentzian metric `g` is spacelike if
`0 < g.inner x v v` or `v = 0`. Counting the zero vector as spacelike is the convention of
Steinbauer. The spacelike vectors point along the directions in which no signal can travel. A
tangent vector is spacelike exactly when it is not causal, so every tangent vector is timelike,
null or spacelike.

The vectors orthogonal to the velocity of an observer are spacelike. They are the directions of
space for this observer. A vector orthogonal to the velocity `v` of a light ray is spacelike
too, unless it is a multiple of `v`.

## ii. Key results

- `LorentzianMetric.IsSpacelike` : a tangent vector which is zero or has a positive scalar product
  with itself.
- `LorentzianMetric.isSpacelike_iff_not_isCausal` : a vector is spacelike exactly when it is not
  causal.
- `LorentzianMetric.isTimelike_or_isNull_or_isSpacelike` : every tangent vector is timelike, null
  or spacelike.
- `LorentzianMetric.IsTimelike.isSpacelike_of_inner_eq_zero` : the vectors orthogonal to a
  timelike vector are spacelike.
- `LorentzianMetric.IsNull.isSpacelike_of_inner_eq_zero` : a vector orthogonal to a null vector
  is spacelike, unless it is a multiple of the null vector.

## iii. Table of contents

- A. Spacelike vectors
- B. Spacelike and causal vectors
- C. The vectors orthogonal to a causal vector

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (spacelike vectors, and footnote 4 for the zero vector),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, Lemma 26 (the
  vectors orthogonal to a timelike vector are spacelike). [ref: oneill1983semi]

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

## A. Spacelike vectors

-/

/-- A tangent vector is spacelike if its scalar product with itself is positive, or if it is zero.
No signal travels along a spacelike direction. -/
def IsSpacelike (v : TangentSpace I x) : Prop := 0 < g.inner x v v ∨ v = 0

variable {g}

lemma isSpacelike_iff : g.IsSpacelike v ↔ 0 < g.inner x v v ∨ v = 0 := Iff.rfl

/-- The zero vector is spacelike. -/
@[simp]
lemma isSpacelike_zero : g.IsSpacelike (0 : TangentSpace I x) := Or.inr rfl

/-- The scalar product of a spacelike vector with itself is not negative. -/
lemma IsSpacelike.inner_self_nonneg (hv : g.IsSpacelike v) : 0 ≤ g.inner x v v := by
  rcases hv with hv | rfl
  · exact hv.le
  · simp

/-- The scalar product of a nonzero spacelike vector with itself is positive. -/
lemma IsSpacelike.inner_self_pos (hv : g.IsSpacelike v) (hv0 : v ≠ 0) : 0 < g.inner x v v :=
  hv.resolve_right hv0

/-- Every multiple of a spacelike vector is spacelike. -/
lemma IsSpacelike.smul (hv : g.IsSpacelike v) (c : ℝ) : g.IsSpacelike (c • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases hv with hv | rfl
  · refine Or.inl ?_
    rw [g.inner_smul_left, g.inner_smul_right, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hc) hv
  · simp

/-- A nonzero multiple of a vector is spacelike exactly when the vector is. -/
lemma isSpacelike_smul_iff {c : ℝ} (hc : c ≠ 0) : g.IsSpacelike (c • v) ↔ g.IsSpacelike v := by
  refine ⟨fun h => ?_, fun h => h.smul c⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹

/-- The opposite of a vector is spacelike exactly when the vector is. -/
@[simp]
lemma isSpacelike_neg_iff : g.IsSpacelike (-v) ↔ g.IsSpacelike v := by
  rw [← neg_one_smul ℝ v, isSpacelike_smul_iff (by norm_num)]

/-!

## B. Spacelike and causal vectors

-/

/-- A tangent vector is spacelike exactly when it is not causal. -/
lemma isSpacelike_iff_not_isCausal : g.IsSpacelike v ↔ ¬ g.IsCausal v := by
  rw [isSpacelike_iff, isCausal_iff_ne_zero_and_inner_self_nonpos, not_and, not_le]
  tauto

/-- A tangent vector is causal exactly when it is not spacelike. -/
lemma isCausal_iff_not_isSpacelike : g.IsCausal v ↔ ¬ g.IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal, not_not]

/-- A spacelike vector is not causal. -/
lemma IsSpacelike.not_isCausal (hv : g.IsSpacelike v) : ¬ g.IsCausal v :=
  isSpacelike_iff_not_isCausal.mp hv

/-- A spacelike vector is not timelike. -/
lemma IsSpacelike.not_isTimelike (hv : g.IsSpacelike v) : ¬ g.IsTimelike v :=
  fun h => hv.not_isCausal h.isCausal

/-- A spacelike vector is not null. -/
lemma IsSpacelike.not_isNull (hv : g.IsSpacelike v) : ¬ g.IsNull v :=
  fun h => hv.not_isCausal h.isCausal

/-- A causal vector is not spacelike. -/
lemma IsCausal.not_isSpacelike (hv : g.IsCausal v) : ¬ g.IsSpacelike v :=
  isCausal_iff_not_isSpacelike.mp hv

variable (g) in
/-- Every tangent vector is timelike, null or spacelike. -/
lemma isTimelike_or_isNull_or_isSpacelike (v : TangentSpace I x) :
    g.IsTimelike v ∨ g.IsNull v ∨ g.IsSpacelike v := by
  rw [← or_assoc, ← isCausal_iff, isSpacelike_iff_not_isCausal]
  exact em _

/-!

## C. The vectors orthogonal to a causal vector

-/

/-- Every vector orthogonal to a timelike vector is spacelike. So the directions of space of an
observer are spacelike. -/
lemma IsTimelike.isSpacelike_of_inner_eq_zero (hv : g.IsTimelike v) (hvw : g.inner x v w = 0) :
    g.IsSpacelike w := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact isSpacelike_zero
  · exact Or.inl (hv.inner_self_pos_of_inner_eq_zero hvw hw)

/-- A vector `w` orthogonal to a null vector `v` is spacelike, unless it is a multiple of `v`. -/
lemma IsNull.isSpacelike_of_inner_eq_zero (hv : g.IsNull v) (hvw : g.inner x v w = 0)
    (hw : ∀ c : ℝ, w ≠ c • v) : g.IsSpacelike w :=
  Or.inl (hv.inner_self_pos_of_inner_eq_zero hvw hw)

end LorentzianMetric

end GeneralRelativity
