/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Causality.LightLike
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# The future light cone

## i. Overview

The future light cone of an event `p` contains the events which a light signal from `p` can reach.
Physlib calls it `futureLightConeBoundary`. In this module we describe it in two ways, by the
Minkowski product and by distance and elapsed time. Light travels at speed `1` in our units, so an
event is on the light cone of `p` when its distance from `p` equals the elapsed time.

We then study future-directed lightlike vectors. These are the nonzero vectors on the future light
cone of the origin, and they give the directions in which light can travel. They are lightlike in
the sense of Physlib's `causalCharacter`, so Physlib's results on lightlike vectors apply to them.
For example, two of them have zero Minkowski product only if they are parallel, by
`minkowskiProduct_eq_zero_iff_of_lightLike`. With at least one dimension of space, every vector is a
combination of two of them. With at least two dimensions of space, light can travel in more than two
directions. With a single dimension of space it can only go left or right.

With positive spatial dimension we can choose a basis of future-directed lightlike vectors.

## ii. Key results

- `Lorentz.Vector.mem_futureLightConeBoundary_iff` : the light cone in terms of the Minkowski
  product.
- `Lorentz.Vector.mem_futureLightConeBoundary_iff_norm_spatialPart_eq` : the light cone in terms of
  distance and elapsed time.
- `Lorentz.Vector.mem_pastLightConeBoundary_iff_mem_futureLightConeBoundary` : the past light cone
  in terms of the future light cone.
- `Lorentz.Vector.causalCharacter_eq_lightLike_of_mem_futureLightConeBoundary` : a vector on the
  future light cone of the origin is lightlike.
- `Lorentz.Vector.exists_eq_smul_add_smul_mem_futureLightConeBoundary` : with at least one dimension
  of space, every vector is a combination of two future-directed lightlike vectors.
- `Lorentz.Vector.exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero` : with at least two
  dimensions of space, there is a future-directed lightlike vector which is not parallel to two
  given ones.

- `Lorentz.Vector.exists_basis_mem_futureLightConeBoundary` : in positive spatial dimension a basis
  can consist entirely of future-directed lightlike vectors.

## iii. Table of contents

- A. The Minkowski product
- B. Distance and elapsed time
- C. Future-directed lightlike vectors

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The Minkowski product

-/

/-- The event `q` is on the future light cone of `p` if and only if the vector from `p` to `q` has
zero Minkowski product with itself and does not point to the past. -/
lemma mem_futureLightConeBoundary_iff {p q : Vector d} :
    q ∈ futureLightConeBoundary p ↔ ⟪q - p, q - p⟫ₘ = 0 ∧ 0 ≤ (q - p).timeComponent := by
  rw [futureLightConeBoundary, Set.mem_ofPred_eq, lightLike_iff_norm_sq_zero]

/-- A vector is on the future light cone of the origin if and only if it has zero Minkowski product
with itself and does not point to the past. -/
lemma mem_futureLightConeBoundary_zero_iff {v : Vector d} :
    v ∈ futureLightConeBoundary 0 ↔ ⟪v, v⟫ₘ = 0 ∧ 0 ≤ v.timeComponent := by
  rw [mem_futureLightConeBoundary_iff, sub_zero]

/-- A vector on the future light cone of the origin has zero Minkowski product with itself. -/
lemma minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary {v : Vector d}
    (hv : v ∈ futureLightConeBoundary 0) : ⟪v, v⟫ₘ = 0 :=
  (mem_futureLightConeBoundary_zero_iff.mp hv).1

/-- A light signal which starts at the event `p` and moves along a vector `v` on the future light
cone of the origin arrives on the future light cone of `p`. -/
lemma add_mem_futureLightConeBoundary {v : Vector d} (hv : v ∈ futureLightConeBoundary 0)
    (p : Vector d) : p + v ∈ futureLightConeBoundary p := by
  rwa [mem_futureLightConeBoundary_iff, add_sub_cancel_left, ← mem_futureLightConeBoundary_zero_iff]

/-- A light signal can travel between two events, in one direction or the other, if and only if the
vector between them has zero Minkowski product with itself. -/
lemma mem_futureLightConeBoundary_or_mem_iff {p q : Vector d} :
    q ∈ futureLightConeBoundary p ∨ p ∈ futureLightConeBoundary q ↔ ⟪q - p, q - p⟫ₘ = 0 := by
  rw [mem_futureLightConeBoundary_iff, mem_futureLightConeBoundary_iff,
    minkowskiProduct_sub_sub_self_comm p q, ← and_or_left,
    timeComponent_sub, timeComponent_sub, sub_nonneg, sub_nonneg]
  exact and_iff_left (le_total _ _)

/-- The event `q` is on the past light cone of `p` if and only if `p` is on the future light cone
of `q`. -/
lemma mem_pastLightConeBoundary_iff_mem_futureLightConeBoundary {p q : Vector d} :
    q ∈ pastLightConeBoundary p ↔ p ∈ futureLightConeBoundary q := by
  rw [pastLightConeBoundary, futureLightConeBoundary, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← neg_sub p q, neg_causalCharacter_eq_self, neg_apply, neg_nonpos]

/-!

## B. Distance and elapsed time

-/

/-- The event `q` is on the future light cone of `p` if and only if their distance equals the
elapsed time, in units where the speed of light is `1`. -/
lemma mem_futureLightConeBoundary_iff_norm_spatialPart_eq {p q : Vector d} :
    q ∈ futureLightConeBoundary p ↔
      ‖q.spatialPart - p.spatialPart‖ = q.timeComponent - p.timeComponent := by
  rw [mem_futureLightConeBoundary_iff, minkowskiProduct_self_eq_sq_sub, sub_eq_zero,
    ← spatialPart_sub, ← timeComponent_sub]
  exact ⟨fun h => ((sq_eq_sq₀ h.2 (norm_nonneg _)).mp h.1).symm,
    fun h => ⟨congrArg (· ^ 2) h.symm, (norm_nonneg _).trans h.le⟩⟩

/-!

## C. Future-directed lightlike vectors

-/

/-- A vector on the future light cone of the origin is lightlike. -/
lemma causalCharacter_eq_lightLike_of_mem_futureLightConeBoundary {v : Vector d}
    (hv : v ∈ futureLightConeBoundary 0) : causalCharacter v = .lightLike := by
  simpa using hv.1

/-- A nonzero vector on the future light cone of the origin has a positive time component. -/
lemma timeComponent_pos_of_mem_futureLightConeBoundary {v : Vector d}
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) : 0 < v.timeComponent :=
  (mem_futureLightConeBoundary_zero_iff.mp hv).2.lt_of_ne'
    (timeComponent_ne_zero_of_lightLike_of_ne_zero
      (causalCharacter_eq_lightLike_of_mem_futureLightConeBoundary hv) hv0)

/-- Light can travel along every axis of space, in both directions. Here `i` is the axis and the
sign `s` is `1` or `-1`. -/
lemma basis_add_smul_basis_mem_futureLightConeBoundary (i : Fin d) {s : ℝ} (hs : s ^ 2 = 1) :
    (basis (Sum.inl 0) + s • basis (Sum.inr i) : Vector d) ∈ futureLightConeBoundary 0 := by
  rw [mem_futureLightConeBoundary_zero_iff]
  constructor
  · simp [minkowskiProduct_basis_add_smul_basis, ← sq, hs]
  · simp

/-- Every vector is a combination of two nonzero future-directed lightlike vectors. This needs at
least one dimension of space. -/
lemma exists_eq_smul_add_smul_mem_futureLightConeBoundary (y : Vector (d + 1)) :
    ∃ u v : Vector (d + 1), (u ∈ futureLightConeBoundary 0 ∧ u ≠ 0) ∧
      (v ∈ futureLightConeBoundary 0 ∧ v ≠ 0) ∧ ∃ a b : ℝ, y = a • u + b • v := by
  obtain ⟨n, hn, hy⟩ := exists_norm_eq_one_and_spatialPart_eq_smul y
  have hnull (m : EuclideanSpace ℝ (Fin (d + 1))) (hm : ‖m‖ = 1) :
      ofTemporalComponent 1 + ofSpatialComponent m ∈ futureLightConeBoundary 0 ∧
        ofTemporalComponent 1 + ofSpatialComponent m ≠ 0 := by
    refine ⟨?_, fun h => by simpa using congrArg timeComponent h⟩
    rw [mem_futureLightConeBoundary_zero_iff, minkowskiProduct_self_eq_sq_sub,
      timeComponent_ofTemporalComponent_add_ofSpatialComponent,
      spatialPart_ofTemporalComponent_add_ofSpatialComponent, hm]
    norm_num
  refine ⟨_, _, hnull n hn, hnull (-n) (by rwa [norm_neg]),
    (y.timeComponent + ‖y.spatialPart‖) / 2, (y.timeComponent - ‖y.spatialPart‖) / 2,
    sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart ?_ ?_)⟩
  · simp only [timeComponent_sub, timeComponent_add, timeComponent_smul,
      timeComponent_ofTemporalComponent, timeComponent_ofSpatialComponent]
    ring
  · simp only [spatialPart_sub, spatialPart_add, spatialPart_smul, spatialPart_ofTemporalComponent,
      spatialPart_ofSpatialComponent]
    rw [hy, norm_smul, hn, norm_norm]
    module

/-- A vector which is orthogonal to all future-directed lightlike vectors is zero. This needs at
least one dimension of space. -/
lemma eq_zero_of_forall_minkowskiProduct_eq_zero {x : Vector (d + 1)}
    (hx : ∀ w ∈ futureLightConeBoundary (0 : Vector (d + 1)), w ≠ 0 → ⟪x, w⟫ₘ = 0) : x = 0 := by
  refine (minkowskiProduct_eq_zero_forall_iff x).mp fun y => ?_
  obtain ⟨u, v, ⟨hu, hu0⟩, ⟨hv, hv0⟩, a, b, rfl⟩ :=
    exists_eq_smul_add_smul_mem_futureLightConeBoundary y
  rw [map_add, map_smul, map_smul, hx u hu hu0, hx v hv hv0, _root_.smul_zero, _root_.smul_zero,
    add_zero]

/-- With at least two dimensions of space, the sum of the squares of the first two space components
of a vector on the light cone is at most the square of its time component. -/
lemma spatialPart_sq_add_sq_le_timeComponent_sq_of_mem_futureLightConeBoundary {u : Vector (d + 2)}
    (hu : u ∈ futureLightConeBoundary 0) :
    u.spatialPart 0 ^ 2 + u.spatialPart 1 ^ 2 ≤ u.timeComponent ^ 2 := by
  have h := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hu
  rw [minkowskiProduct_self_eq_sq_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_succ] at h
  simp only [Real.norm_eq_abs, sq_abs, Fin.succ_zero_eq_one] at h
  have h2 : 0 ≤ ∑ i : Fin d, u.spatialPart i.succ.succ ^ 2 := by positivity
  linarith

/-- With at least two dimensions of space, and for any two nonzero future-directed lightlike
vectors, there is a third one which is not orthogonal to either of them. So it is not parallel to
them. In one dimension of space this fails, because light can only go left or right. -/
lemma exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero {u v : Vector (d + 2)}
    (hu : u ∈ futureLightConeBoundary 0) (hu0 : u ≠ 0)
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) :
    ∃ w ∈ futureLightConeBoundary (0 : Vector (d + 2)), w ≠ 0 ∧ ⟪u, w⟫ₘ ≠ 0 ∧ ⟪v, w⟫ₘ ≠ 0 := by
  by_contra! h
  have hw (i : Fin (d + 2)) (s : ℝ) (hs : s ^ 2 = 1) :
      u.timeComponent - s * u.spatialPart i = 0 ∨ v.timeComponent - s * v.spatialPart i = 0 := by
    rw [← minkowskiProduct_basis_add_smul_basis, ← minkowskiProduct_basis_add_smul_basis]
    refine or_iff_not_imp_left.mpr (h _ (basis_add_smul_basis_mem_futureLightConeBoundary i hs) ?_)
    exact fun h0 => by simpa [basis_apply] using congrArg (· (Sum.inl 0)) h0
  have hut := timeComponent_pos_of_mem_futureLightConeBoundary hu hu0
  have hvt := timeComponent_pos_of_mem_futureLightConeBoundary hv hv0
  have hus := spatialPart_sq_add_sq_le_timeComponent_sq_of_mem_futureLightConeBoundary hu
  have hvs := spatialPart_sq_add_sq_le_timeComponent_sq_of_mem_futureLightConeBoundary hv
  rcases hw 0 1 (by norm_num) with h1 | h1 <;> rcases hw 0 (-1) (by norm_num) with h2 | h2 <;>
    rcases hw 1 1 (by norm_num) with h3 | h3 <;> nlinarith

/-- In positive spatial dimension the future-directed lightlike vectors span spacetime. -/
lemma span_futureLightConeBoundary_diff_singleton_zero_eq_top (d : ℕ) :
    Submodule.span ℝ (futureLightConeBoundary (0 : Vector (d + 1)) \ {0}) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨u, v, hu, hv, a, b, rfl⟩ :=
    exists_eq_smul_add_smul_mem_futureLightConeBoundary y
  exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span hu))
    (Submodule.smul_mem _ b (Submodule.subset_span hv))

/-- In positive spatial dimension spacetime admits a basis of future-directed lightlike vectors. -/
lemma exists_basis_mem_futureLightConeBoundary (d : ℕ) :
    ∃ b : Module.Basis (Fin (d + 2)) ℝ (Vector (d + 1)),
      ∀ i, b i ∈ futureLightConeBoundary 0 := by
  obtain ⟨s, hs, hspan, hlin⟩ := exists_linearIndependent ℝ
    (futureLightConeBoundary (0 : Vector (d + 1)) \ {0})
  rw [span_futureLightConeBoundary_diff_singleton_zero_eq_top] at hspan
  let b := Module.Basis.mk hlin (by rw [Subtype.range_coe, hspan])
  let := Fintype.ofEquiv _ (b.indexEquiv basis).symm
  have hcard : Fintype.card s = d + 2 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis basis,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨b.reindex (Fintype.equivFinOfCardEq hcard), fun i => ?_⟩
  simp only [Module.Basis.reindex_apply, b, Module.Basis.coe_mk]
  exact (hs (Subtype.property _)).1

end Vector

end Lorentz
