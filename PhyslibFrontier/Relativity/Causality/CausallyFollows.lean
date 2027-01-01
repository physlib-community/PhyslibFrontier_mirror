/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Causality.CausallyFollows
public import Physlib.Relativity.LorentzGroup.Orthochronous.Basic
public import PhyslibFrontier.Relativity.Causality.FutureLightConeBoundary
public import PhyslibFrontier.Relativity.Causality.InteriorFutureLightCone
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ray
/-!

# The causal order of Minkowski spacetime

## i. Overview

Physlib defines when an event is in the causal future of another event (`causallyFollows`). In this
module we prove the basic properties of this relation, the causal order.

A signal from `p` can reach `q` when the distance between them is at most the elapsed time, in
units where the speed of light is `1`. So a four-vector in the causal future of the origin has
Euclidean norm at most `√2` times its time component. From this description we also show that
the causal order is a partial order, and that it can be recovered from the light cones or from the
chronological order.
We also show that translations, dilations and orthochronous Lorentz transformations preserve the
causal order.

## ii. Key results

- `causallyPrecedes_iff_causallyFollows` : the causal past in terms of the causal future.
- `causallyFollows_iff_norm_spatialPart_le` : causal order in terms of distance and elapsed time.
- `norm_le_sqrt_two_mul_timeComponent_of_causallyFollows` : in the causal future of the origin, the
  Euclidean norm of a four-vector is at most `√2` times its time component.
- `causallyFollows_zero_basis_inl` : the unit vector in the time direction is in the causal
  future of the origin.
- `causallyFollows_trans`, `causallyFollows_antisymm` : the causal order is a partial order.
- `mem_interiorFutureLightCone_of_causallyFollows_of_mem`,
  `mem_interiorFutureLightCone_of_mem_of_causallyFollows` : a causal step before or after a
  chronological one gives a chronological one.
- `exists_mem_futureLightConeBoundary_of_causallyFollows` : causally related events are joined by
  two successive light signals.
- `timeComponent_smul_spatialPart_of_mem_futureLightConeBoundary` : the events between the two ends
  of a light signal lie on its straight path.
- `causallyFollows_lorentzGroup_smul_iff` : orthochronous Lorentz transformations preserve the
  causal order.
- `minkowskiProduct_pos_of_causallyFollows_of_mem_interiorFutureLightCone` : a nonzero
  four-vector in the causal future of the origin has positive Minkowski product with every
  four-vector in the chronological future of the origin.

## iii. Table of contents

- A. Distance and elapsed time
- B. The causal order is a partial order
- C. Light signals
- D. Events between two given events
- E. Transformations which preserve the causal order
- F. Sums and Minkowski products

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open InnerProductSpace

variable {d : ℕ}

/-!

## A. Distance and elapsed time

-/

/-- An event is in the causal future of another event if and only if it is in the chronological
future of that event or on its future light cone. -/
lemma causallyFollows_iff {p q : Vector d} :
    causallyFollows p q ↔ q ∈ interiorFutureLightCone p ∨ q ∈ futureLightConeBoundary p := Iff.rfl

/-- An event `q` causally precedes an event `p` if and only if `p` is in the causal future of
`q`. -/
lemma causallyPrecedes_iff_causallyFollows {p q : Vector d} :
    causallyPrecedes p q ↔ causallyFollows q p :=
  or_congr mem_interiorPastLightCone_iff_mem_interiorFutureLightCone
    mem_pastLightConeBoundary_iff_mem_futureLightConeBoundary

/-- A four-vector `u` in the causal future of the origin has Euclidean norm at most `√2` times its
time component. Its spatial part is no longer than its time component. -/
lemma norm_le_sqrt_two_mul_timeComponent_of_causallyFollows {u : Vector d}
    (hu : causallyFollows 0 u) : ‖u‖ ≤ √2 * u.timeComponent := by
  have hs := norm_spatialPart_le_timeComponent_of_causallyFollows hu
  have ht : 0 ≤ u.timeComponent := (norm_nonneg _).trans hs
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_sq ht, ← Real.sqrt_mul zero_le_two,
    norm_sq_eq_timeComponent_sq_add_norm_spatialPart_sq]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u.spatialPart])

/-- The event `q` is in the causal future of `p` if and only if their distance is at most the
elapsed time, in units where the speed of light is `1`. -/
lemma causallyFollows_iff_norm_spatialPart_le {p q : Vector d} :
    causallyFollows p q ↔
      ‖q.spatialPart - p.spatialPart‖ ≤ q.timeComponent - p.timeComponent := by
  rw [causallyFollows_iff, mem_interiorFutureLightCone_iff_norm_spatialPart_lt,
    mem_futureLightConeBoundary_iff_norm_spatialPart_eq, le_iff_lt_or_eq]

/-- The chronological future is the causal future without the light cone. -/
lemma mem_interiorFutureLightCone_iff_causallyFollows_and_notMem {p q : Vector d} :
    q ∈ interiorFutureLightCone p ↔ causallyFollows p q ∧ q ∉ futureLightConeBoundary p := by
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, causallyFollows_iff_norm_spatialPart_le,
    mem_futureLightConeBoundary_iff_norm_spatialPart_eq, lt_iff_le_and_ne]

/-- The events on the future light cone of `p` are in the causal future of `p`. -/
lemma causallyFollows_of_mem_futureLightConeBoundary {p q : Vector d}
    (h : q ∈ futureLightConeBoundary p) : causallyFollows p q :=
  causallyFollows_iff_norm_spatialPart_le.mpr
    (mem_futureLightConeBoundary_iff_norm_spatialPart_eq.mp h).le

/-- The unit vector in the time direction is in the causal future of the origin. -/
lemma causallyFollows_zero_basis_inl : causallyFollows 0 (basis (Sum.inl 0) : Vector d) := by
  rw [causallyFollows_zero_iff, minkowskiProduct_basis_inl_self, timeComponent_basis_sum_inl]
  exact ⟨zero_le_one, zero_le_one⟩

/-!

## B. The causal order is a partial order

-/

/-- Every event is in its own causal future. -/
@[simp]
lemma causallyFollows_refl (p : Vector d) : causallyFollows p p := by
  simp [causallyFollows_iff_norm_spatialPart_le]

/-- If `q` is in the causal future of `p`, and `r` is in the causal future of `q`, then `r` is in
the causal future of `p`. -/
lemma causallyFollows_trans {p q r : Vector d} (hpq : causallyFollows p q)
    (hqr : causallyFollows q r) : causallyFollows p r := by
  rw [causallyFollows_iff_norm_spatialPart_le] at *
  linarith [norm_sub_le_norm_sub_add_norm_sub r.spatialPart q.spatialPart p.spatialPart]

/-- Two events which are each in the causal future of the other are the same event. So there are
no causal loops. -/
lemma causallyFollows_antisymm {p q : Vector d} (hpq : causallyFollows p q)
    (hqp : causallyFollows q p) : p = q := by
  rw [causallyFollows_iff_norm_spatialPart_le] at *
  have h1 := norm_nonneg (q.spatialPart - p.spatialPart)
  have h2 := norm_nonneg (p.spatialPart - q.spatialPart)
  refine (sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart (u := q - p) ?_ ?_)).symm
  · rw [timeComponent_sub]
    linarith
  · rw [spatialPart_sub, ← norm_eq_zero]
    linarith

/-- If every event in the chronological future of `q` is in that of `p`, then `q` is in the causal
future of `p`. So the chronological order determines the causal order. -/
lemma causallyFollows_of_interiorFutureLightCone_subset {p q : Vector d}
    (h : interiorFutureLightCone q ⊆ interiorFutureLightCone p) : causallyFollows p q := by
  rw [causallyFollows_iff_norm_spatialPart_le]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hp := h (add_smul_basis_mem_interiorFutureLightCone q hε)
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, spatialPart_add, spatialPart_smul,
    spatialPart_basis_inl, timeComponent_add, timeComponent_smul, timeComponent_basis_sum_inl,
    _root_.smul_zero, add_zero] at hp
  linarith

/-- If `q` is in the causal future of `p`, and `r` is in the chronological future of `q`, then `r`
is in the chronological future of `p`. -/
lemma mem_interiorFutureLightCone_of_causallyFollows_of_mem {p q r : Vector d}
    (hpq : causallyFollows p q) (hqr : r ∈ interiorFutureLightCone q) :
    r ∈ interiorFutureLightCone p := by
  rw [causallyFollows_iff_norm_spatialPart_le] at hpq
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt] at *
  linarith [norm_sub_le_norm_sub_add_norm_sub r.spatialPart q.spatialPart p.spatialPart]

/-- If `q` is in the chronological future of `p`, and `r` is in the causal future of `q`, then `r`
is in the chronological future of `p`. -/
lemma mem_interiorFutureLightCone_of_mem_of_causallyFollows {p q r : Vector d}
    (hpq : q ∈ interiorFutureLightCone p) (hqr : causallyFollows q r) :
    r ∈ interiorFutureLightCone p := by
  rw [causallyFollows_iff_norm_spatialPart_le] at hqr
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt] at *
  linarith [norm_sub_le_norm_sub_add_norm_sub r.spatialPart q.spatialPart p.spatialPart]

/-!

## C. Light signals

-/

/-- If `q` is in the causal future of `p`, then a light signal sent from `p` can be reflected at
some event `r` so that it arrives at `q`. This needs at least one dimension of space. -/
lemma exists_mem_futureLightConeBoundary_of_causallyFollows {p q : Vector (d + 1)}
    (h : causallyFollows p q) :
    ∃ r ∈ futureLightConeBoundary p, q ∈ futureLightConeBoundary r := by
  rw [causallyFollows_iff_norm_spatialPart_le] at h
  obtain ⟨n, hn, hDn⟩ := exists_norm_eq_one_and_spatialPart_eq_smul (q - p)
  rw [spatialPart_sub] at hDn
  set D := ‖q.spatialPart - p.spatialPart‖ with hD
  set T := q.timeComponent - p.timeComponent with hT
  have hD0 : 0 ≤ D := norm_nonneg _
  refine ⟨ofTemporalComponent (p.timeComponent + (T + D) / 2) +
    ofSpatialComponent (p.spatialPart + ((T + D) / 2) • n), ?_, ?_⟩ <;>
    rw [mem_futureLightConeBoundary_iff_norm_spatialPart_eq,
      spatialPart_ofTemporalComponent_add_ofSpatialComponent,
      timeComponent_ofTemporalComponent_add_ofSpatialComponent]
  · rw [add_sub_cancel_left, norm_smul, hn, Real.norm_of_nonneg (by linarith)]
    ring
  · rw [← sub_sub, hDn, ← sub_smul, norm_smul, hn, Real.norm_of_nonpos (by linarith)]
    linarith

/-!

## D. Events between two given events

-/

/-- Every event between the two ends of a light signal lies on the straight path of the signal. -/
lemma timeComponent_smul_spatialPart_of_mem_futureLightConeBoundary {p q r : Vector d}
    (h : q ∈ futureLightConeBoundary p) (hpr : causallyFollows p r) (hrq : causallyFollows r q) :
    (q.timeComponent - p.timeComponent) • (r.spatialPart - p.spatialPart) =
      (r.timeComponent - p.timeComponent) • (q.spatialPart - p.spatialPart) := by
  rw [mem_futureLightConeBoundary_iff_norm_spatialPart_eq] at h
  rw [causallyFollows_iff_norm_spatialPart_le] at hpr hrq
  have hadd : r.spatialPart - p.spatialPart + (q.spatialPart - r.spatialPart) =
      q.spatialPart - p.spatialPart := by abel
  have htri := norm_add_le (r.spatialPart - p.spatialPart) (q.spatialPart - r.spatialPart)
  rw [hadd] at htri
  have hray := (sameRay_iff_norm_add (x := r.spatialPart - p.spatialPart)
    (y := q.spatialPart - r.spatialPart)).mpr (by rw [hadd]; linarith)
  have hsmul := sameRay_iff_norm_smul_eq.mp hray
  rw [show ‖r.spatialPart - p.spatialPart‖ = r.timeComponent - p.timeComponent by linarith,
    show ‖q.spatialPart - r.spatialPart‖ = q.timeComponent - r.timeComponent by linarith] at hsmul
  rw [← hadd, _root_.smul_add, hsmul, ← add_smul]
  congr 1
  ring

/-- An event `r` halfway in time between `p` and `q`, and displaced by `x` from the midpoint in
space, is causally between `p` and `q` when the displacement is small enough for a signal to make
the detour. -/
lemma causallyFollows_and_causallyFollows_of_spatialPart_eq_midpoint_add
    {p q r : Vector d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖q.spatialPart - p.spatialPart‖ + 2 * ‖x‖ ≤ q.timeComponent - p.timeComponent)
    (hrt : r.timeComponent = (p.timeComponent + q.timeComponent) / 2)
    (hrx : r.spatialPart = midpoint ℝ p.spatialPart q.spatialPart + x) :
    causallyFollows p r ∧ causallyFollows r q := by
  have hhalf : ‖(1 / 2 : ℝ) • (q.spatialPart - p.spatialPart)‖ =
      ‖q.spatialPart - p.spatialPart‖ / 2 := by
    rw [norm_smul]
    norm_num
    ring
  simp only [causallyFollows_iff_norm_spatialPart_le, hrt, hrx, midpoint_eq_smul_add]
  constructor
  · rw [show (⅟2 : ℝ) • (p.spatialPart + q.spatialPart) + x - p.spatialPart =
      (1 / 2 : ℝ) • (q.spatialPart - p.spatialPart) + x by rw [invOf_eq_inv]; module]
    linarith [norm_add_le ((1 / 2 : ℝ) • (q.spatialPart - p.spatialPart)) x]
  · rw [show q.spatialPart - ((⅟2 : ℝ) • (p.spatialPart + q.spatialPart) + x) =
      (1 / 2 : ℝ) • (q.spatialPart - p.spatialPart) - x by rw [invOf_eq_inv]; module]
    linarith [norm_sub_le ((1 / 2 : ℝ) • (q.spatialPart - p.spatialPart)) x]

/-!

## E. Transformations which preserve the causal order

-/

/-- Translations of spacetime preserve the causal order. -/
lemma causallyFollows_add_right_iff {p q a : Vector d} :
    causallyFollows (p + a) (q + a) ↔ causallyFollows p q := by
  rw [causallyFollows_iff_norm_spatialPart_le, causallyFollows_iff_norm_spatialPart_le,
    spatialPart_add, spatialPart_add, timeComponent_add, timeComponent_add,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Dilations of spacetime by a positive factor preserve the causal order. -/
lemma causallyFollows_smul_iff {c : ℝ} (hc : 0 < c) {p q : Vector d} :
    causallyFollows (c • p) (c • q) ↔ causallyFollows p q := by
  rw [causallyFollows_iff_norm_spatialPart_le, causallyFollows_iff_norm_spatialPart_le,
    spatialPart_smul, spatialPart_smul, timeComponent_smul, timeComponent_smul,
    ← _root_.smul_sub, ← mul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc]

/-- Orthochronous Lorentz transformations preserve the causal order. -/
lemma causallyFollows_lorentzGroup_smul {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) {p q : Vector d} (h : causallyFollows p q) :
    causallyFollows (Λ • p) (Λ • q) := by
  have h0 := causallyFollows_zero_sub h
  have hv : causallyFollows 0 (LorentzGroup.toVector Λ⁻¹) := by
    rw [causallyFollows_zero_iff, LorentzGroup.toVector_minkowskiProduct_self,
      ← LorentzGroup.isOrthochronous_iff_toVector_timeComponet_nonneg]
    exact ⟨zero_le_one, LorentzGroup.isOrthochronous_inv_iff.mpr hΛ⟩
  have h1 : causallyFollows 0 (Λ • (q - p)) := by
    rw [causallyFollows_zero_iff, minkowskiProduct_invariant,
      LorentzGroup.smul_timeComponent_eq_toVector_minkowskiProduct]
    exact ⟨(causallyFollows_zero_iff.mp h0).1, (by positivity : (0 : ℝ) ≤ _).trans
      (sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hv h0)⟩
  simpa [smul_sub] using (causallyFollows_add_right_iff (a := Λ • p)).mpr h1

/-- An orthochronous Lorentz transformation preserves the causal order in both directions. -/
lemma causallyFollows_lorentzGroup_smul_iff {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) {p q : Vector d} :
    causallyFollows (Λ • p) (Λ • q) ↔ causallyFollows p q := by
  refine ⟨fun h => ?_, causallyFollows_lorentzGroup_smul hΛ⟩
  simpa using causallyFollows_lorentzGroup_smul (LorentzGroup.isOrthochronous_inv_iff.mpr hΛ) h

/-!

## F. Sums and Minkowski products

-/

/-- The causal future of the origin is closed under addition. -/
lemma causallyFollows_zero_add {u v : Vector d} (hu : causallyFollows 0 u)
    (hv : causallyFollows 0 v) : causallyFollows 0 (u + v) := by
  have h := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hu hv
  have h0 := causallyFollows_zero_iff.mp hu
  have h1 := causallyFollows_zero_iff.mp hv
  refine causallyFollows_zero_iff.mpr ⟨?_, ?_⟩
  · rw [minkowskiProduct_add_self]
    nlinarith [mul_nonneg (Real.sqrt_nonneg ⟪u, u⟫ₘ) (Real.sqrt_nonneg ⟪v, v⟫ₘ)]
  · rw [timeComponent_add]
    exact add_nonneg h0.2 h1.2

/-- A nonzero four-vector in the causal future of the origin has positive Minkowski product with
every four-vector in the chronological future of the origin. -/
lemma minkowskiProduct_pos_of_causallyFollows_of_mem_interiorFutureLightCone {a b : Vector d}
    (ha : causallyFollows 0 a) (ha0 : a ≠ 0) (hb : b ∈ interiorFutureLightCone 0) :
    0 < ⟪a, b⟫ₘ := by
  rcases causallyFollows_iff.mp ha with h | h
  · have haa := (mem_interiorFutureLightCone_iff.mp h).1
    have hbb := (mem_interiorFutureLightCone_iff.mp hb).1
    rw [sub_zero] at haa hbb
    exact (mul_pos (Real.sqrt_pos.mpr haa) (Real.sqrt_pos.mpr hbb)).trans_le
      (sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows ha
        (causallyFollows_iff.mpr (Or.inl hb)))
  · rw [minkowskiProduct_symm]
    simpa using minkowskiProduct_pos_of_mem_interiorFutureLightCone hb h ha0

end Vector

end Lorentz
