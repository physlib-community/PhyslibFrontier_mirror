/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.IsNull
/-!

# Causal vectors

## i. Overview

A tangent vector `v` at an event `x` of a spacetime with Lorentzian metric `g` is causal if it is
timelike or null. The causal vectors are the velocities of everything which can carry a signal,
massive particles and light rays. Equivalently, `v` is causal if it is not zero and
`g.inner x v v ≤ 0`.

A timelike vector is never orthogonal to a causal vector. Two causal vectors can only be
orthogonal if both are null and one is a multiple of the other. The reverse Cauchy-Schwarz
inequality `g.inner x v v * g.inner x w w ≤ g.inner x v w ^ 2` holds for a causal vector `v` and
any tangent vector `w`.

## ii. Key results

- `LorentzianMetric.IsCausal` : a tangent vector which is timelike or null.
- `LorentzianMetric.isCausal_iff_ne_zero_and_inner_self_nonpos` : a vector is causal exactly when
  it is not zero and its scalar product with itself is not positive.
- `LorentzianMetric.IsTimelike.inner_ne_zero_of_isCausal` : a timelike vector is never orthogonal
  to a causal vector.
- `LorentzianMetric.IsCausal.isNull_of_inner_eq_zero` : a causal vector orthogonal to a causal
  vector is null.
- `LorentzianMetric.IsCausal.exists_eq_smul_of_inner_eq_zero` : two orthogonal causal vectors are
  multiples of each other.
- `LorentzianMetric.IsCausal.inner_self_mul_inner_self_le_inner_sq` : the reverse Cauchy-Schwarz
  inequality for a causal vector.

## iii. Table of contents

- A. Causal vectors
- B. Orthogonal causal vectors
- C. The reverse Cauchy-Schwarz inequality

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (causal vectors),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5, the section on
  Lorentz causal character (orthogonal causal vectors). [ref: oneill1983semi]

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

## A. Causal vectors

-/

/-- A tangent vector is causal if it is timelike or null. Causal vectors are the velocities of
massive particles and of light rays. -/
def IsCausal (v : TangentSpace I x) : Prop := g.IsTimelike v ∨ g.IsNull v

variable {g}

lemma isCausal_iff : g.IsCausal v ↔ g.IsTimelike v ∨ g.IsNull v := Iff.rfl

/-- A timelike vector is causal. -/
lemma IsTimelike.isCausal (hv : g.IsTimelike v) : g.IsCausal v := Or.inl hv

/-- A null vector is causal. -/
lemma IsNull.isCausal (hv : g.IsNull v) : g.IsCausal v := Or.inr hv

/-- A causal vector is not zero. -/
lemma IsCausal.ne_zero (hv : g.IsCausal v) : v ≠ 0 :=
  hv.elim IsTimelike.ne_zero IsNull.ne_zero

/-- The scalar product of a causal vector with itself is not positive. -/
lemma IsCausal.inner_self_nonpos (hv : g.IsCausal v) : g.inner x v v ≤ 0 :=
  hv.elim (fun h => h.inner_self_neg.le) (fun h => h.inner_self_eq_zero.le)

/-- A tangent vector is causal exactly when it is not zero and its scalar product with itself is
not positive. -/
lemma isCausal_iff_ne_zero_and_inner_self_nonpos :
    g.IsCausal v ↔ v ≠ 0 ∧ g.inner x v v ≤ 0 := by
  refine ⟨fun h => ⟨h.ne_zero, h.inner_self_nonpos⟩, fun ⟨h0, h⟩ => ?_⟩
  exact h.lt_or_eq.imp id (fun h => ⟨h0, h⟩)

/-- The zero vector is not causal. -/
@[simp]
lemma not_isCausal_zero : ¬ g.IsCausal (0 : TangentSpace I x) := fun h => h.ne_zero rfl

/-- A nonzero multiple of a vector is causal exactly when the vector is. -/
lemma isCausal_smul_iff {c : ℝ} (hc : c ≠ 0) : g.IsCausal (c • v) ↔ g.IsCausal v := by
  rw [isCausal_iff, isCausal_iff, isTimelike_smul_iff hc, isNull_smul_iff hc]

/-- The opposite of a vector is causal exactly when the vector is. -/
@[simp]
lemma isCausal_neg_iff : g.IsCausal (-v) ↔ g.IsCausal v := by
  rw [isCausal_iff, isCausal_iff, isTimelike_neg_iff, isNull_neg_iff]

/-!

## B. Orthogonal causal vectors

-/

/-- A timelike vector is never orthogonal to a causal vector. So no observer has a velocity
orthogonal to that of a massive particle or of a light ray. -/
lemma IsTimelike.inner_ne_zero_of_isCausal (hv : g.IsTimelike v) (hw : g.IsCausal w) :
    g.inner x v w ≠ 0 :=
  hw.elim hv.inner_ne_zero hv.inner_ne_zero_of_isNull

/-- A causal vector which is orthogonal to a causal vector is null. -/
lemma IsCausal.isNull_of_inner_eq_zero (hv : g.IsCausal v) (hw : g.IsCausal w)
    (hvw : g.inner x v w = 0) : g.IsNull v :=
  hv.resolve_left fun h => h.inner_ne_zero_of_isCausal hw hvw

/-- Two orthogonal causal vectors are multiples of each other. -/
lemma IsCausal.exists_eq_smul_of_inner_eq_zero (hv : g.IsCausal v) (hw : g.IsCausal w)
    (hvw : g.inner x v w = 0) : ∃ c : ℝ, w = c • v :=
  ((hv.isNull_of_inner_eq_zero hw hvw).inner_eq_zero_iff
    (hw.isNull_of_inner_eq_zero hv (by rw [g.inner_comm, hvw]))).mp hvw

/-!

## C. The reverse Cauchy-Schwarz inequality

-/

/-- The reverse Cauchy-Schwarz inequality for a causal vector `v` and any tangent vector `w`. The
product of the scalar products of `v` and of `w` with themselves is at most the square of the
scalar product of `v` with `w`. -/
lemma IsCausal.inner_self_mul_inner_self_le_inner_sq (hv : g.IsCausal v)
    (w : TangentSpace I x) : g.inner x v v * g.inner x w w ≤ g.inner x v w ^ 2 := by
  rcases hv with hv | hv
  · exact hv.inner_self_mul_inner_self_le_inner_sq w
  · rw [hv.inner_self_eq_zero, zero_mul]
    exact sq_nonneg _

end LorentzianMetric

end GeneralRelativity
