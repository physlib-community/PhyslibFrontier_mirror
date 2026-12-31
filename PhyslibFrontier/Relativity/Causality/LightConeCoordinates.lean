/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausallyFollows
/-!

# Light cone coordinates in one spatial dimension

## i. Overview

In one dimension of space, the two directions of light propagation give a coordinate system.
We use units in which the speed of light is one and take the sum and difference of time and
position, without a normalization factor. A signal can travel from one event to another exactly
when neither coordinate decreases. Both increase strictly for timelike motion
towards the future. Along a light ray one coordinate stays constant.

## ii. Key results

- `Lorentz.Vector.lightConeCoordinates` : the linear change to light cone coordinates in one
  dimension of space.
- `Lorentz.Vector.causallyFollows_iff_lightConeCoordinates_le` : the causal order in one
  dimension of space is the product order in light cone coordinates.
- `Lorentz.Vector.mem_interiorFutureLightCone_iff_lightConeCoordinates_lt` : both light cone
  coordinates increase strictly for future-directed timelike motion in one spatial dimension.
- `Lorentz.Vector.lightConeCoordinates_fst_eq_or_snd_eq_of_mem_futureLightConeBoundary` :
  in one spatial dimension a light signal preserves one light cone coordinate.

## iii. Table of contents

- A. The coordinate transformation
- B. The causal order

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz.Vector

/-!

## A. The coordinate transformation

-/

/-- Light cone coordinates in one dimension of space, with the sum of time and position first. -/
noncomputable def lightConeCoordinates : Vector 1 ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.timeComponent + p.spatialPart 0, p.timeComponent - p.spatialPart 0)
  invFun z := ofTemporalComponent ((z.1 + z.2) / 2) +
    ofSpatialComponent (WithLp.toLp 2 fun _ => (z.1 - z.2) / 2)
  left_inv p := by
    apply sub_eq_zero.mp
    apply eq_zero_of_timeComponent_of_spatialPart
    · rw [timeComponent_sub, timeComponent_ofTemporalComponent_add_ofSpatialComponent]
      ring
    · rw [spatialPart_sub, spatialPart_ofTemporalComponent_add_ofSpatialComponent]
      ext i
      fin_cases i
      simp
  right_inv z := by
    ext <;> dsimp only <;> rw [timeComponent_ofTemporalComponent_add_ofSpatialComponent,
      ← spatialPart_apply_eq_toCoord, spatialPart_ofTemporalComponent_add_ofSpatialComponent]
      <;> simp <;> ring
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' c p := by
    ext <;> simp <;> ring

lemma lightConeCoordinates_apply (p : Vector 1) :
    lightConeCoordinates p = (p.timeComponent + p.spatialPart 0,
      p.timeComponent - p.spatialPart 0) := rfl

lemma lightConeCoordinates_symm_apply (z : ℝ × ℝ) :
    lightConeCoordinates.symm z = ofTemporalComponent ((z.1 + z.2) / 2) +
      ofSpatialComponent (WithLp.toLp 2 fun _ => (z.1 - z.2) / 2) := rfl

/-!

## B. The causal order

-/

/-- In one spatial dimension an event lies in the causal future of another exactly when both
light cone coordinates are at least as large. -/
lemma causallyFollows_iff_lightConeCoordinates_le {p q : Vector 1} :
    causallyFollows p q ↔ lightConeCoordinates p ≤ lightConeCoordinates q := by
  rw [causallyFollows_iff_norm_spatialPart_le, EuclideanSpace.norm_eq,
    lightConeCoordinates_apply, lightConeCoordinates_apply, Prod.le_def]
  simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_abs, Real.norm_eq_abs,
    PiLp.sub_apply, abs_le]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- In one spatial dimension an event lies in the chronological future of another exactly when both
light cone coordinates are strictly larger. -/
lemma mem_interiorFutureLightCone_iff_lightConeCoordinates_lt {p q : Vector 1} :
    q ∈ interiorFutureLightCone p ↔
      (lightConeCoordinates p).1 < (lightConeCoordinates q).1 ∧
      (lightConeCoordinates p).2 < (lightConeCoordinates q).2 := by
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, EuclideanSpace.norm_eq,
    lightConeCoordinates_apply, lightConeCoordinates_apply]
  simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_abs, Real.norm_eq_abs,
    PiLp.sub_apply, abs_lt]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- In one spatial dimension a light signal leaves one light cone coordinate unchanged. -/
lemma lightConeCoordinates_fst_eq_or_snd_eq_of_mem_futureLightConeBoundary {p q : Vector 1}
    (hq : q ∈ futureLightConeBoundary p) :
    (lightConeCoordinates q).1 = (lightConeCoordinates p).1 ∨
      (lightConeCoordinates q).2 = (lightConeCoordinates p).2 := by
  rw [mem_futureLightConeBoundary_iff_norm_spatialPart_eq, EuclideanSpace.norm_eq] at hq
  simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_abs, Real.norm_eq_abs,
    PiLp.sub_apply] at hq
  simp only [lightConeCoordinates_apply]
  rcases le_total (q.spatialPart 0) (p.spatialPart 0) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hq
    left
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hq
    right
    linarith

end Lorentz.Vector
