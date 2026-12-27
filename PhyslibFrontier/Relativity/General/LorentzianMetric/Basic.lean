/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibFrontier.Relativity.General.SpacetimeManifold
/-!

# Lorentzian metrics

## i. Overview

In general relativity the gravitational field is described by a Lorentzian metric `g` on the
manifold `M` of events. At each event `x` the metric is a scalar product `g.inner x v w` of tangent
vectors `v` and `w`. It measures times, lengths and angles, as the Minkowski product does in
special relativity.

The scalar product is symmetric and has signature `(-, +, ..., +)`. This is the convention of
Steinbauer, and it is the opposite of the convention `(+, -, ..., -)` of Physlib's Minkowski
product. The signature is stated through an observer. There is a tangent vector `u`, the velocity
of an observer, with `g.inner x u u < 0`. The nonzero vectors orthogonal to `u` are the directions
of space for this observer. On them the scalar product is positive. It follows that the metric is
nondegenerate, so only the zero vector is orthogonal to every tangent vector.

The metric is of class `C^n` as a function of the event, so the scalar product of two `C^n` vector
fields is a `C^n` function on spacetime. The scalar product of two continuous vector fields is
continuous. The classical singularity theorems take a smooth metric, and their low regularity
extensions take `n = 1`.

## ii. Key results

- `LorentzianMetric` : a `C^n` field of symmetric scalar products of signature `(-, +, ..., +)` on
  the tangent spaces of a spacetime manifold.
- `LorentzianMetric.forall_inner_eq_zero_iff` : only the zero vector is orthogonal to every tangent
  vector.
- `LorentzianMetric.contMDiff_inner` : the scalar product of two `C^n` vector fields is a `C^n`
  function on spacetime.
- `LorentzianMetric.continuous_inner` : the scalar product of two continuous vector fields is a
  continuous function on spacetime.
- `LorentzianMetric.continuous_inner_along` : the scalar product is continuous when the two vectors
  and their event depend continuously on a parameter.

## iii. Table of contents

- A. Lorentzian metrics
- B. The scalar product of tangent vectors
- C. The scalar product of vector fields

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (Lorentzian metrics and their signature),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]

-/

@[expose] public section

open Bundle

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-!

## A. Lorentzian metrics

-/

variable (I n M) in
/-- A Lorentzian metric of class `C^n` on the spacetime manifold `M`. It gives each tangent space
a symmetric scalar product of signature `(-, +, ..., +)`, which is a `C^n` function of the event.
In general relativity it describes the gravitational field. -/
structure LorentzianMetric where
  /-- The scalar product of two tangent vectors at the event `x`. -/
  inner (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  /-- The scalar product is symmetric. -/
  inner_comm' (x : M) (v w : TangentSpace I x) : inner x v w = inner x w v
  /-- The signature is `(-, +, ..., +)`. The scalar product of some tangent vector `u` with itself
  is negative, and that of every nonzero vector orthogonal to `u` is positive. -/
  exists_inner_self_neg (x : M) : ∃ u : TangentSpace I x, inner x u u < 0 ∧
    ∀ w : TangentSpace I x, inner x u w = 0 → w ≠ 0 → 0 < inner x w w
  /-- The scalar product is a `C^n` function of the event. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (inner x))

namespace LorentzianMetric

variable (g : LorentzianMetric I n M) {x : M}

/-!

## B. The scalar product of tangent vectors

-/

/-- The scalar product of two tangent vectors does not depend on their order. -/
lemma inner_comm (v w : TangentSpace I x) : g.inner x v w = g.inner x w v :=
  g.inner_comm' x v w

/-- A real factor `c` of the first vector can be taken out of the scalar product. -/
lemma inner_smul_left (c : ℝ) (v w : TangentSpace I x) :
    g.inner x (c • v) w = c * g.inner x v w := by
  rw [ContinuousLinearMap.map_smul₂, smul_eq_mul]

/-- A real factor `c` of the second vector can be taken out of the scalar product. -/
lemma inner_smul_right (c : ℝ) (v w : TangentSpace I x) :
    g.inner x v (c • w) = c * g.inner x v w := by
  rw [map_smul, smul_eq_mul]

/-- The scalar product of a sum `v + w` with itself is
`g.inner x v v + 2 * g.inner x v w + g.inner x w w`. -/
lemma inner_add_add_self (v w : TangentSpace I x) :
    g.inner x (v + w) (v + w) = g.inner x v v + 2 * g.inner x v w + g.inner x w w := by
  rw [ContinuousLinearMap.map_add₂, map_add, map_add, g.inner_comm w v]
  ring

/-- The scalar product of a difference `v - w` with itself is
`g.inner x v v - 2 * g.inner x v w + g.inner x w w`. -/
lemma inner_sub_sub_self (v w : TangentSpace I x) :
    g.inner x (v - w) (v - w) = g.inner x v v - 2 * g.inner x v w + g.inner x w w := by
  rw [ContinuousLinearMap.map_sub₂, map_sub, map_sub, g.inner_comm w v]
  ring

variable (x) in
/-- The scalar product of a tangent vector with itself is a continuous function of the vector. -/
lemma continuous_inner_self : Continuous fun v : TangentSpace I x => g.inner x v v := by
  have h (B : E →L[ℝ] E →L[ℝ] ℝ) : Continuous fun v : E => B v v :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  exact h (g.inner x)

/-- The only tangent vector orthogonal to every tangent vector is zero, so the metric is
nondegenerate. -/
lemma forall_inner_eq_zero_iff {v : TangentSpace I x} :
    (∀ w : TangentSpace I x, g.inner x v w = 0) ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h w => by simp [h]⟩
  obtain ⟨u, -, hu⟩ := g.exists_inner_self_neg x
  by_contra hv
  exact (hu v (by rw [g.inner_comm, h u]) hv).ne' (h v)

/-!

## C. The scalar product of vector fields

-/

/-- The scalar product of two `C^n` vector fields is a `C^n` function on spacetime. -/
lemma contMDiff_inner {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent n (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ) n (fun x ↦ g.inner x (X x) (Y x)) := by
  have h : ContMDiff I (I.prod 𝓘(ℝ)) n
      (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (g.inner x (X x) (Y x))) :=
    fun x ↦ ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (g.contMDiff x) (hX x) (hY x)
  exact fun x ↦ (contMDiffAt_totalSpace_iff.mp (h x)).2

/-- The scalar product of two tangent vectors is a continuous function of a parameter `z` if both
vectors and their common event `b z` depend continuously on `z`. -/
lemma continuous_inner_along {Z : Type*} [TopologicalSpace Z] {b : Z → M}
    {X Y : (z : Z) → TangentSpace I (b z)}
    (hX : Continuous (fun z ↦ (⟨b z, X z⟩ : TangentBundle I M)))
    (hY : Continuous (fun z ↦ (⟨b z, Y z⟩ : TangentBundle I M))) :
    Continuous (fun z ↦ g.inner (b z) (X z) (Y z)) := by
  have hb : Continuous b := (FiberBundle.continuous_proj E (TangentSpace I)).comp hX
  have h : Continuous (fun z ↦
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b z) (g.inner (b z) (X z) (Y z))) :=
    Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (g.contMDiff.continuous.comp hb) hX hY
  exact (Bundle.Trivial.homeomorphProd M ℝ).continuous.snd.comp h

/-- The scalar product of two continuous vector fields is a continuous function on spacetime. -/
lemma continuous_inner {X Y : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : Continuous (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ g.inner x (X x) (Y x)) :=
  g.continuous_inner_along hX hY

end LorentzianMetric

end GeneralRelativity
