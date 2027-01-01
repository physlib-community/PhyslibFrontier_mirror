/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Causality.TimeLike
public import PhyslibFrontier.Relativity.Causality.FutureLightConeBoundary
/-!

# The chronological future

## i. Overview

The chronological future of an event `p` contains the events which an observer with mass can reach
from `p`. It is the interior of the future light cone, and Physlib calls it
`interiorFutureLightCone`. In this module we describe it in two ways, by the Minkowski product and
by distance and elapsed time. An event is in the chronological future of `p` when its distance from
`p` is less than the elapsed time, in units where the speed of light is `1`.

We also compare chronological futures with light signals. Take a light signal from `p` to a
different event `q`. The light ray through `p` and `q` contains the signal and continues it in both
directions. The vector from `p` to an event `x` is orthogonal to the signal if and only if no
observer with mass can travel between `x` and any event of this light ray. So cause and effect
determine which vectors are orthogonal to a light signal.

## ii. Key results

- `Lorentz.Vector.mem_interiorFutureLightCone_iff` : the chronological future in terms of the
  Minkowski product.
- `Lorentz.Vector.mem_interiorFutureLightCone_iff_norm_spatialPart_lt` : the chronological future in
  terms of distance and elapsed time.
- `Lorentz.Vector.mem_interiorPastLightCone_iff_mem_interiorFutureLightCone` : the chronological
  past in terms of the chronological future.
- `Lorentz.Vector.add_smul_basis_mem_interiorFutureLightCone` : an observer at rest travels into the
  chronological future.
- `Lorentz.Vector.minkowskiProduct_eq_zero_iff_forall_notMem_interiorFutureLightCone` : the vector
  from the start of a light signal to an event is orthogonal to the signal if and only if no
  observer with mass can travel between the event and the light ray which contains the signal. The
  light ray continues the signal in both directions.
- `Lorentz.Vector.isOpen_interiorFutureLightCone_zero` : the chronological future of the origin is
  open.

## iii. Table of contents

- A. The Minkowski product
- B. Distance and elapsed time
- C. An observer at rest
- D. Orthogonality to light signals
- E. The chronological future of the origin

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

/-- The event `q` is in the chronological future of `p` if and only if the vector from `p` to `q`
has a positive Minkowski product with itself and points to the future. -/
lemma mem_interiorFutureLightCone_iff {p q : Vector d} :
    q ∈ interiorFutureLightCone p ↔ 0 < ⟪q - p, q - p⟫ₘ ∧ 0 < (q - p).timeComponent := by
  rw [interiorFutureLightCone, Set.mem_ofPred_eq, timeLike_iff_norm_sq_pos]

/-- An observer with mass can travel between two events, in one direction or the other, if and only
if the vector between them has a positive Minkowski product with itself. -/
lemma mem_interiorFutureLightCone_or_mem_iff {p q : Vector d} :
    q ∈ interiorFutureLightCone p ∨ p ∈ interiorFutureLightCone q ↔ 0 < ⟪q - p, q - p⟫ₘ := by
  rw [mem_interiorFutureLightCone_iff, mem_interiorFutureLightCone_iff,
    minkowskiProduct_sub_sub_self_comm p q, ← and_or_left,
    timeComponent_sub, timeComponent_sub, sub_pos, sub_pos]
  refine and_iff_left_of_imp fun h => lt_or_gt_of_ne fun ht => ?_
  rw [minkowskiProduct_self_eq_sq_sub, timeComponent_sub, ht, sub_self] at h
  nlinarith [sq_nonneg ‖(q - p).spatialPart‖]

/-- The event `q` is in the chronological past of `p` if and only if `p` is in the chronological
future of `q`. -/
lemma mem_interiorPastLightCone_iff_mem_interiorFutureLightCone {p q : Vector d} :
    q ∈ interiorPastLightCone p ↔ p ∈ interiorFutureLightCone q := by
  rw [interiorPastLightCone, interiorFutureLightCone, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← neg_sub p q, neg_causalCharacter_eq_self, neg_apply, neg_lt_zero]

/-!

## B. Distance and elapsed time

-/

/-- The event `q` is in the chronological future of `p` if and only if their distance is less than
the elapsed time, in units where the speed of light is `1`. -/
lemma mem_interiorFutureLightCone_iff_norm_spatialPart_lt {p q : Vector d} :
    q ∈ interiorFutureLightCone p ↔
      ‖q.spatialPart - p.spatialPart‖ < q.timeComponent - p.timeComponent := by
  rw [mem_interiorFutureLightCone_iff, minkowskiProduct_self_eq_sq_sub, sub_pos,
    ← spatialPart_sub, ← timeComponent_sub]
  refine ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) h.2.le).mp h.1, fun h => ?_⟩
  have h0 := (norm_nonneg _).trans_lt h
  exact ⟨(sq_lt_sq₀ (norm_nonneg _) h0.le).mpr h, h0⟩

/-!

## C. An observer at rest

-/

/-- An observer at rest at the event `p` later reaches events in the chronological future of
`p`. -/
lemma add_smul_basis_mem_interiorFutureLightCone (p : Vector d) {t : ℝ} (ht : 0 < t) :
    p + t • basis (Sum.inl 0) ∈ interiorFutureLightCone p := by
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, spatialPart_add, spatialPart_smul,
    spatialPart_basis_inl, timeComponent_add, timeComponent_smul, timeComponent_basis_sum_inl]
  simpa using ht

/-!

## D. Orthogonality to light signals

-/

/-- If `q` is in the chronological future of `p`, then the vector from `p` to `q` has a positive
Minkowski product with every nonzero future-directed lightlike vector `v`. -/
lemma minkowskiProduct_pos_of_mem_interiorFutureLightCone {p q v : Vector d}
    (hpq : q ∈ interiorFutureLightCone p) (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) :
    0 < ⟪q - p, v⟫ₘ := by
  have ht := timeComponent_pos_of_mem_futureLightConeBoundary hv hv0
  have hnull := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv
  rw [minkowskiProduct_self_eq_sq_sub, sub_eq_zero, sq_eq_sq₀ ht.le (norm_nonneg _)] at hnull
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, ← spatialPart_sub,
    ← timeComponent_sub] at hpq
  rw [minkowskiProduct_eq_timeComponent_spatialPart]
  have hcs := real_inner_le_norm (q - p).spatialPart v.spatialPart
  rw [← hnull] at hcs
  nlinarith

/-- Take a light ray through the event `p` along the lightlike vector `v`. If the vector from `p` to
an event `x` is not orthogonal to the ray, then an observer with mass can travel between `x` and
some event of the ray, in one direction or the other. -/
lemma exists_mem_interiorFutureLightCone_or_mem_of_minkowskiProduct_ne_zero {p v x : Vector d}
    (hv : ⟪v, v⟫ₘ = 0) (hx : ⟪x - p, v⟫ₘ ≠ 0) :
    ∃ s : ℝ, x ∈ interiorFutureLightCone (p + s • v) ∨ p + s • v ∈ interiorFutureLightCone x := by
  refine ⟨(⟪x - p, x - p⟫ₘ - 1) / (2 * ⟪x - p, v⟫ₘ), ?_⟩
  rw [mem_interiorFutureLightCone_or_mem_iff, ← sub_sub, minkowskiProduct_sub_sub_self,
    minkowskiProduct_smul_self, hv, map_smul, smul_eq_mul]
  refine one_pos.trans_eq ?_
  field_simp
  ring

/-- Orthogonality to a light signal in terms of cause and effect. Take a light signal from
`p` to a different event `q`. For any event `x`, the vector from `p` to `x` is orthogonal to the
signal if and only if no observer with mass can travel between `x` and an event `r` of the light ray
through `p` and `q`. This light ray continues the signal in both directions. It consists of exactly
the events which light signals can connect to both `p` and `q`. -/
lemma minkowskiProduct_eq_zero_iff_forall_notMem_interiorFutureLightCone {p q x : Vector d}
    (hpq : q ∈ futureLightConeBoundary p) (hne : q ≠ p) :
    ⟪x - p, q - p⟫ₘ = 0 ↔ ∀ r, (r ∈ futureLightConeBoundary p ∨ p ∈ futureLightConeBoundary r) →
      (r ∈ futureLightConeBoundary q ∨ q ∈ futureLightConeBoundary r) →
        x ∉ interiorFutureLightCone r ∧ r ∉ interiorFutureLightCone x := by
  have hv : q - p ∈ futureLightConeBoundary 0 := by
    rwa [mem_futureLightConeBoundary_zero_iff, ← mem_futureLightConeBoundary_iff]
  have hself := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv
  have hpos {a b : Vector d} (h : b ∈ interiorFutureLightCone a) : 0 < ⟪b - a, q - p⟫ₘ :=
    minkowskiProduct_pos_of_mem_interiorFutureLightCone h hv (sub_ne_zero.mpr hne)
  simp only [mem_futureLightConeBoundary_or_mem_iff]
  constructor
  · intro hx r hrp hrq
    rw [← sub_sub_sub_cancel_right r q p, minkowskiProduct_sub_sub_self, hrp, hself] at hrq
    have hxr : ⟪x - r, q - p⟫ₘ = 0 := by
      rw [← sub_sub_sub_cancel_right x r p, ContinuousLinearMap.map_sub₂]
      linarith
    refine ⟨fun h => (hpos h).ne' hxr, fun h => (hpos h).ne' ?_⟩
    rw [← neg_sub x r, map_neg, _root_.neg_apply, hxr, neg_zero]
  · intro h
    by_contra hx
    obtain ⟨s, hs⟩ := exists_mem_interiorFutureLightCone_or_mem_of_minkowskiProduct_ne_zero hself hx
    have hr := h (p + s • (q - p))
      (by rw [add_sub_cancel_left, minkowskiProduct_smul_self, hself, mul_zero])
      (by rw [show p + s • (q - p) - q = (s - 1) • (q - p) by module,
        minkowskiProduct_smul_self, hself, mul_zero])
    exact hs.elim hr.1 hr.2

/-!

## E. The chronological future of the origin

-/

/-- A four-vector is in the chronological future of the origin if and only if its spatial part is
shorter than its time component. -/
lemma mem_interiorFutureLightCone_zero_iff {u : Vector d} :
    u ∈ interiorFutureLightCone 0 ↔ ‖u.spatialPart‖ < u.timeComponent := by
  have h0s : (0 : Vector d).spatialPart = 0 := rfl
  have h0t : (0 : Vector d).timeComponent = 0 := rfl
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, h0s, h0t, sub_zero, sub_zero]

/-- The chronological future of the origin is closed under positive rescaling. -/
lemma smul_mem_interiorFutureLightCone_zero {t : ℝ} (ht : 0 < t) {u : Vector d}
    (hu : u ∈ interiorFutureLightCone 0) : t • u ∈ interiorFutureLightCone 0 := by
  rw [mem_interiorFutureLightCone_zero_iff] at *
  rw [spatialPart_smul, timeComponent_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_lt_mul_of_pos_left hu ht

/-- The chronological future of the origin is open. -/
lemma isOpen_interiorFutureLightCone_zero :
    IsOpen (interiorFutureLightCone 0 : Set (Vector d)) := by
  have h : interiorFutureLightCone 0 =
      {u : Vector d | ‖spatialCLM d u‖ < temporalCLM d u} := by
    ext u
    exact mem_interiorFutureLightCone_zero_iff
  rw [h]
  exact isOpen_lt (spatialCLM d).continuous.norm (temporalCLM d).continuous

end Vector

end Lorentz
