/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.InteriorFutureLightCone
/-!

# Ratios of squared spacetime intervals

## i. Overview

Two successive events on an inertial worldline set a scale for measuring squared intervals.
For a third event, the ratios measured from the two endpoints determine its time coordinate
in the observer's rest frame in these units. Equal ratios select the plane of simultaneity
through the midpoint.

## ii. Key results

- `SpaceTime.intervalRatio_eq_iff_minkowskiProduct_eq_zero` : equal ratios characterize
  simultaneity with the midpoint in the observer's rest frame.
- `SpaceTime.minkowskiProduct_eq_of_intervalRatio_eq` : matching both interval ratios implies
  equal rest-frame time coordinates for a fixed observer.

## iii. Table of contents

- A. Squared intervals in observer units
- B. Time coordinates in the rest frame

## iv. References

-/

@[expose] public section

open Lorentz.Vector

namespace SpaceTime

variable {d : ℕ} {p q x y : SpaceTime d}

/-!

## A. Squared intervals in observer units

-/

/-- The signed squared interval from the reference event `p` to the event `x`, divided by
that from `p` to the calibration event `q`. This removes the arbitrary choice of scale in
causal geometry. For a null calibration interval the ratio is set to zero. -/
noncomputable def intervalRatio (p q x : SpaceTime d) : ℝ :=
  ⟪x - p, x - p⟫ₘ / ⟪q - p, q - p⟫ₘ

lemma intervalRatio_eq_div (p q x : SpaceTime d) :
    intervalRatio p q x = ⟪x - p, x - p⟫ₘ / ⟪q - p, q - p⟫ₘ := rfl

lemma intervalRatio_eq_iff_of_minkowskiProduct_ne_zero (h : ⟪q - p, q - p⟫ₘ ≠ 0) :
    intervalRatio p q x = intervalRatio p q y ↔ ⟪x - p, x - p⟫ₘ = ⟪y - p, y - p⟫ₘ := by
  rw [intervalRatio_eq_div, intervalRatio_eq_div, div_left_inj₀ h]

/-- An event is simultaneous with the midpoint of a timelike segment in its rest frame
exactly when the signed squared intervals from the event to the two endpoints are equal. -/
lemma intervalRatio_eq_iff_minkowskiProduct_eq_zero (h : q ∈ interiorFutureLightCone p) :
    intervalRatio p q x = intervalRatio q p x ↔
      ⟪q - p, x - p - (1 / 2 : ℝ) • (q - p)⟫ₘ = 0 := by
  have hn := (mem_interiorFutureLightCone_iff.mp h).1.ne'
  rw [intervalRatio_eq_div, intervalRatio_eq_div, minkowskiProduct_sub_sub_self_comm p q,
    div_left_inj₀ hn, minkowskiProduct_sub_sub_self_comm x q,
    show q - x = q - p - (x - p) by abel, minkowskiProduct_sub_sub_self (q - p),
    map_sub _ (x - p) ((1 / 2 : ℝ) • (q - p)), map_smul, smul_eq_mul]
  constructor <;> intro he <;> linarith

/-!

## B. Time coordinates in the rest frame

-/

/-- Two events with the same signed squared interval to each endpoint of a timelike
segment have the same time coordinate in the segment's rest frame. -/
lemma minkowskiProduct_eq_of_intervalRatio_eq (h : q ∈ interiorFutureLightCone p)
    (hp : intervalRatio p q x = intervalRatio p q y)
    (hq : intervalRatio q p x = intervalRatio q p y) :
    ⟪q - p, x - p⟫ₘ = ⟪q - p, y - p⟫ₘ := by
  have hn := (mem_interiorFutureLightCone_iff.mp h).1.ne'
  have hn' : ⟪p - q, p - q⟫ₘ ≠ 0 := by rwa [minkowskiProduct_sub_sub_self_comm]
  rw [intervalRatio_eq_iff_of_minkowskiProduct_ne_zero hn] at hp
  rw [intervalRatio_eq_iff_of_minkowskiProduct_ne_zero hn',
    minkowskiProduct_sub_sub_self_comm x q, minkowskiProduct_sub_sub_self_comm y q,
    show q - x = q - p - (x - p) by abel, show q - y = q - p - (y - p) by abel,
    minkowskiProduct_sub_sub_self (q - p), minkowskiProduct_sub_sub_self (q - p), hp] at hq
  linarith

end SpaceTime
