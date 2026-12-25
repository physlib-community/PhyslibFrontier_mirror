/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.IsTimelike
/-!

# Null vectors

## i. Overview

A tangent vector `v` at an event `x` of a spacetime with Lorentzian metric `g` is null if it is
not zero and `g.inner x v v = 0`. The null vectors are the velocities of light rays. At each event
they form the light cone.

A timelike vector is never orthogonal to a null vector. So no observer has a velocity orthogonal
to that of a light ray.

Let `v` be the velocity of a light ray. Every vector `w` orthogonal to `v` which is not a multiple
of `v` has `0 < g.inner x w w`. So two light rays with orthogonal velocities travel along the same
line. This positivity is what later makes the cross-section of a beam of light rays a Euclidean
space, on which the expansion of the beam is defined.

## ii. Key results

- `LorentzianMetric.IsNull` : a nonzero tangent vector whose scalar product with itself vanishes.
- `LorentzianMetric.IsTimelike.inner_ne_zero_of_isNull` : a timelike vector is never orthogonal to
  a null vector.
- `LorentzianMetric.IsNull.inner_self_pos_of_inner_eq_zero` : a vector orthogonal to a null vector
  has a positive scalar product with itself, unless it is a multiple of the null vector.
- `LorentzianMetric.IsNull.inner_eq_zero_iff` : two null vectors are orthogonal exactly when one
  is a multiple of the other.

## iii. Table of contents

- A. Null vectors
- B. Null and timelike vectors
- C. The vectors orthogonal to a null vector

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (null vectors),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, the section on
  Lorentz causal character (the vectors orthogonal to a null vector). [ref: oneill1983semi]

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

## A. Null vectors

-/

/-- A tangent vector is null if it is not zero and its scalar product with itself vanishes. Null
vectors are the velocities of light rays. -/
def IsNull (v : TangentSpace I x) : Prop := v ≠ 0 ∧ g.inner x v v = 0

variable {g}

lemma isNull_iff : g.IsNull v ↔ v ≠ 0 ∧ g.inner x v v = 0 := Iff.rfl

/-- A null vector is not zero. -/
lemma IsNull.ne_zero (hv : g.IsNull v) : v ≠ 0 := hv.1

/-- The scalar product of a null vector with itself vanishes. -/
lemma IsNull.inner_self_eq_zero (hv : g.IsNull v) : g.inner x v v = 0 := hv.2

/-- The zero vector is not null. -/
@[simp]
lemma not_isNull_zero : ¬ g.IsNull (0 : TangentSpace I x) := fun h => h.ne_zero rfl

/-- A nonzero multiple of a vector is null exactly when the vector is. -/
lemma isNull_smul_iff {c : ℝ} (hc : c ≠ 0) : g.IsNull (c • v) ↔ g.IsNull v := by
  simp [isNull_iff, hc]

/-- The opposite of a vector is null exactly when the vector is. -/
@[simp]
lemma isNull_neg_iff : g.IsNull (-v) ↔ g.IsNull v := by
  rw [← neg_one_smul ℝ v, isNull_smul_iff (by norm_num)]

/-!

## B. Null and timelike vectors

-/

/-- A null vector is not timelike. -/
lemma IsNull.not_isTimelike (hv : g.IsNull v) : ¬ g.IsTimelike v :=
  fun h => h.inner_self_neg.ne hv.inner_self_eq_zero

/-- A timelike vector is not null. -/
lemma IsTimelike.not_isNull (hv : g.IsTimelike v) : ¬ g.IsNull v :=
  fun h => h.not_isTimelike hv

/-- A timelike vector is never orthogonal to a null vector. So no observer has a velocity
orthogonal to that of a light ray. -/
lemma IsTimelike.inner_ne_zero_of_isNull (hv : g.IsTimelike v) (hw : g.IsNull w) :
    g.inner x v w ≠ 0 :=
  fun h => (hv.inner_self_pos_of_inner_eq_zero h hw.ne_zero).ne' hw.inner_self_eq_zero

/-!

## C. The vectors orthogonal to a null vector

-/

/-- A vector `w` orthogonal to a null vector `v` has a positive scalar product with itself, unless
it is a multiple of `v`. -/
lemma IsNull.inner_self_pos_of_inner_eq_zero (hv : g.IsNull v) (hvw : g.inner x v w = 0)
    (hw : ∀ c : ℝ, w ≠ c • v) : 0 < g.inner x w w := by
  obtain ⟨u, hu⟩ := g.exists_isTimelike x
  have huv := hu.inner_ne_zero_of_isNull hv
  set z : TangentSpace I x := w - (g.inner x u w / g.inner x u v) • v with hz
  have huz : g.inner x u z = 0 := by
    simp only [hz, map_sub, g.inner_smul_right]
    field_simp
    ring
  have hzz : g.inner x z z = g.inner x w w := by
    simp only [hz, g.inner_sub_sub_self, g.inner_smul_left, g.inner_smul_right,
      g.inner_comm w v, hvw, hv.inner_self_eq_zero]
    ring
  rw [← hzz]
  exact hu.inner_self_pos_of_inner_eq_zero huz (sub_ne_zero.mpr (hw _))

/-- Two null vectors are orthogonal exactly when one is a multiple of the other. So two light rays
through an event have orthogonal velocities exactly when they travel along the same line. -/
lemma IsNull.inner_eq_zero_iff (hv : g.IsNull v) (hw : g.IsNull w) :
    g.inner x v w = 0 ↔ ∃ c : ℝ, w = c • v := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hc
    exact (hv.inner_self_pos_of_inner_eq_zero h (not_exists.mp hc)).ne' hw.inner_self_eq_zero
  · rintro ⟨c, rfl⟩
    rw [g.inner_smul_right, hv.inner_self_eq_zero, mul_zero]

end LorentzianMetric

end GeneralRelativity
