/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.LightConeCoordinates
/-!

# Causally related events

## i. Overview

Two events are causally related when a signal can travel from one of them to the other, in either
direction. They are not causally related exactly when the vector between them is spacelike. In this
module we use causally related events to describe the light cone by the causal order alone.

The idea is that nothing can overtake light. The events between the two ends of a light signal all
lie on its path, so any two of them are causally related. If a slower signal can also make the
journey, then there is time for detours. Two signals which make detours in opposite directions pass
through events which are not causally related.

We also count directions of light propagation. In at least two spatial dimensions a flash can
reach three receivers at pairwise spacelike separated events.
This is impossible in one spatial dimension.

## ii. Key results

- `Lorentz.Vector.minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated` : the vector between
  two events is spacelike if and only if the events are not causally related.
- `Lorentz.Vector.causallyRelated_of_mem_futureLightConeBoundary` : events between the two ends of a
  light signal are causally related.
- `Lorentz.Vector.exists_not_causallyRelated_of_mem_interiorFutureLightCone` : a slower signal
  leaves time for detours.
- `Lorentz.Vector.mem_futureLightConeBoundary_iff_forall_causallyFollows` : the light cone in terms
  of the causal order alone.
- `Lorentz.Vector.causallyRelated_or_of_mem_futureLightConeBoundary` : in one spatial dimension,
  three events on a future light cone cannot be pairwise spacelike separated.
- `Lorentz.Vector.exists_mem_futureLightConeBoundary_not_causallyRelated` : every future light cone
  contains three pairwise spacelike separated events in at least two spatial dimensions.

## iii. Table of contents

- A. Causally related events
- B. Events between two given events
- C. The light cone in terms of the causal order
- D. Light signals in three directions

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. Causally related events

-/

/-- Two events are causally related if and only if one of them is in the causal future of the
other. -/
lemma causallyRelated_iff {p q : Vector d} :
    causallyRelated p q ↔ causallyFollows p q ∨ causallyFollows q p := Iff.rfl

/-- Being causally related does not depend on the order of the two events. -/
lemma causallyRelated_comm {p q : Vector d} : causallyRelated p q ↔ causallyRelated q p := by
  rw [causallyRelated_iff, causallyRelated_iff, or_comm]

/-- The vector between two events is spacelike if and only if the events are not causally
related. -/
lemma minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated {p q : Vector d} :
    ⟪q - p, q - p⟫ₘ < 0 ↔ ¬ causallyRelated p q := by
  rw [causallyRelated_iff, causallyFollows_iff, causallyFollows_iff, or_or_or_comm,
    mem_interiorFutureLightCone_or_mem_iff, mem_futureLightConeBoundary_or_mem_iff,
    eq_comm (b := 0), ← le_iff_lt_or_eq, not_le]

/-!

## B. Events between two given events

-/

/-- Any two events between the two ends of a light signal are causally related. -/
lemma causallyRelated_of_mem_futureLightConeBoundary {p q r s : Vector d}
    (h : q ∈ futureLightConeBoundary p) (hpr : causallyFollows p r) (hrq : causallyFollows r q)
    (hps : causallyFollows p s) (hsq : causallyFollows s q) : causallyRelated r s := by
  wlog hrs : r.timeComponent ≤ s.timeComponent generalizing r s
  · exact causallyRelated_comm.mp (this hps hsq hpr hrq (le_of_not_ge hrs))
  refine causallyRelated_iff.mpr (Or.inl ?_)
  have hr := timeComponent_smul_spatialPart_of_mem_futureLightConeBoundary h hpr hrq
  have hs := timeComponent_smul_spatialPart_of_mem_futureLightConeBoundary h hps hsq
  rw [mem_futureLightConeBoundary_iff_norm_spatialPart_eq] at h
  rw [causallyFollows_iff_norm_spatialPart_le] at *
  set T := q.timeComponent - p.timeComponent with hT
  have hT0 : 0 ≤ T := h ▸ norm_nonneg _
  rcases hT0.eq_or_lt with hT0 | hT0
  · have h1 := norm_nonneg (r.spatialPart - p.spatialPart)
    have h2 := norm_nonneg (q.spatialPart - s.spatialPart)
    have h3 := norm_sub_le_norm_sub_add_norm_sub s.spatialPart p.spatialPart r.spatialPart
    rw [norm_sub_rev p.spatialPart] at h3
    have h4 := norm_nonneg (s.spatialPart - p.spatialPart)
    have h5 := norm_nonneg (q.spatialPart - r.spatialPart)
    linarith
  · have hdiff : T • (s.spatialPart - r.spatialPart) =
        (s.timeComponent - r.timeComponent) • (q.spatialPart - p.spatialPart) := by
      rw [← sub_sub_sub_cancel_right s.spatialPart r.spatialPart p.spatialPart, _root_.smul_sub,
        hs, hr, ← sub_smul, sub_sub_sub_cancel_right]
    have hnorm := congrArg norm hdiff
    rw [norm_smul, norm_smul, h, Real.norm_of_nonneg hT0.le, Real.norm_of_nonneg (by linarith),
      mul_comm] at hnorm
    exact (mul_right_cancel₀ hT0.ne' hnorm).le

/-- If `q` is in the chronological future of `p`, then there are two events causally between `p` and
`q` which are not causally related to each other. This needs at least one dimension of space. -/
lemma exists_not_causallyRelated_of_mem_interiorFutureLightCone {p q : Vector (d + 1)}
    (h : q ∈ interiorFutureLightCone p) :
    ∃ r s, (causallyFollows p r ∧ causallyFollows r q) ∧
      (causallyFollows p s ∧ causallyFollows s q) ∧ ¬ causallyRelated r s := by
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt] at h
  obtain ⟨x, hx0, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 ∧
      ‖q.spatialPart - p.spatialPart‖ + 2 * ‖x‖ = q.timeComponent - p.timeComponent := by
    refine ⟨EuclideanSpace.single 0 ((q.timeComponent - p.timeComponent -
      ‖q.spatialPart - p.spatialPart‖) / 2), ?_, ?_⟩
    · simpa [sub_eq_zero] using h.ne'
    · rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      ring
  refine ⟨_, _, causallyFollows_and_causallyFollows_of_spatialPart_eq_midpoint_add hx.le
    (timeComponent_ofTemporalComponent_add_ofSpatialComponent _ _)
    (spatialPart_ofTemporalComponent_add_ofSpatialComponent _ _),
    causallyFollows_and_causallyFollows_of_spatialPart_eq_midpoint_add (x := -x)
    (by rw [norm_neg, hx])
    (timeComponent_ofTemporalComponent_add_ofSpatialComponent _ _)
    (spatialPart_ofTemporalComponent_add_ofSpatialComponent _ _), ?_⟩
  have hpos : 0 < ‖x + x‖ := by
    rw [← two_smul ℝ x]
    exact norm_pos_iff.mpr (smul_ne_zero two_ne_zero hx0)
  rw [causallyRelated_iff, causallyFollows_iff_norm_spatialPart_le,
    causallyFollows_iff_norm_spatialPart_le, norm_sub_rev,
    spatialPart_ofTemporalComponent_add_ofSpatialComponent,
    spatialPart_ofTemporalComponent_add_ofSpatialComponent]
  simpa using norm_pos_iff.mp hpos

/-!

## C. The light cone in terms of the causal order

-/

/-- The future light cone is determined by the causal order alone. The event `q` is on the future
light cone of `p` if and only if `q` is in the causal future of `p`, and any two events causally
between `p` and `q` are causally related. This needs at least one dimension of space. -/
lemma mem_futureLightConeBoundary_iff_forall_causallyFollows {p q : Vector (d + 1)} :
    q ∈ futureLightConeBoundary p ↔ causallyFollows p q ∧
      ∀ r s, causallyFollows p r ∧ causallyFollows r q → causallyFollows p s ∧ causallyFollows s q →
        causallyRelated r s := by
  refine ⟨fun h => ⟨causallyFollows_of_mem_futureLightConeBoundary h, fun r s hr hs =>
    causallyRelated_of_mem_futureLightConeBoundary h hr.1 hr.2 hs.1 hs.2⟩, fun ⟨hpq, h⟩ => ?_⟩
  by_contra hq
  obtain ⟨r, s, hr, hs, hrs⟩ := exists_not_causallyRelated_of_mem_interiorFutureLightCone
    (mem_interiorFutureLightCone_iff_causallyFollows_and_notMem.mpr ⟨hpq, hq⟩)
  exact hrs (h r s hr hs)

/-!

## D. Light signals in three directions

-/

/-- In one spatial dimension events sharing a light cone coordinate are causally related. -/
lemma causallyRelated_of_lightConeCoordinates_fst_eq_or_snd_eq {p q : Vector 1}
    (h : (lightConeCoordinates q).1 = (lightConeCoordinates p).1 ∨
      (lightConeCoordinates q).2 = (lightConeCoordinates p).2) : causallyRelated p q := by
  simp only [causallyRelated_iff, causallyFollows_iff_lightConeCoordinates_le, Prod.le_def]
  rcases h with h | h
  · simpa [h] using le_total (lightConeCoordinates p).2 (lightConeCoordinates q).2
  · simpa [h] using le_total (lightConeCoordinates p).1 (lightConeCoordinates q).1

/-- In one spatial dimension at least two of any three events on the same future light cone
are causally related. -/
lemma causallyRelated_or_of_mem_futureLightConeBoundary {p x y z : Vector 1}
    (hx : x ∈ futureLightConeBoundary p) (hy : y ∈ futureLightConeBoundary p)
    (hz : z ∈ futureLightConeBoundary p) :
    causallyRelated x y ∨ causallyRelated x z ∨ causallyRelated y z := by
  have h := @lightConeCoordinates_fst_eq_or_snd_eq_of_mem_futureLightConeBoundary p
  have h' := @causallyRelated_of_lightConeCoordinates_fst_eq_or_snd_eq
  rcases h hx with hx | hx <;> rcases h hy with hy | hy
  · exact .inl (h' (.inl (hy.trans hx.symm)))
  · rcases h hz with hz | hz
    · exact .inr (.inl (h' (.inl (hz.trans hx.symm))))
    · exact .inr (.inr (h' (.inr (hz.trans hy.symm))))
  · rcases h hz with hz | hz
    · exact .inr (.inr (h' (.inl (hz.trans hy.symm))))
    · exact .inr (.inl (h' (.inr (hz.trans hx.symm))))
  · exact .inl (h' (.inr (hy.trans hx.symm)))

/-- Distinct simultaneous events are spacelike separated. -/
lemma not_causallyRelated_of_timeComponent_eq_of_spatialPart_ne {p q : Vector d}
    (ht : p.timeComponent = q.timeComponent) (hx : p.spatialPart ≠ q.spatialPart) :
    ¬ causallyRelated p q := by
  simp [causallyRelated_iff, causallyFollows_iff_norm_spatialPart_le, ht, sub_eq_zero, hx, hx.symm]

/-- In at least two spatial dimensions every future light cone contains three pairwise
spacelike separated events. -/
lemma exists_mem_futureLightConeBoundary_not_causallyRelated (p : Vector (d + 2)) :
    ∃ x y z : Vector (d + 2), x ∈ futureLightConeBoundary p ∧ y ∈ futureLightConeBoundary p ∧
      z ∈ futureLightConeBoundary p ∧ ¬ causallyRelated x y ∧ ¬ causallyRelated x z ∧
        ¬ causallyRelated y z := by
  let f (u : EuclideanSpace ℝ (Fin (d + 2))) :=
    p + (ofTemporalComponent 1 + ofSpatialComponent u)
  have space (u) : (f u).spatialPart = p.spatialPart + u := by
    dsimp only [f]
    rw [spatialPart_add, spatialPart_ofTemporalComponent_add_ofSpatialComponent]
  have light (u) (hu : ‖u‖ = 1) : f u ∈ futureLightConeBoundary p := by
    rw [mem_futureLightConeBoundary_iff_norm_spatialPart_eq]
    rw [space, add_sub_cancel_left, hu]
    simp [f]
  have sep (u v) (h : u ≠ v) : ¬ causallyRelated (f u) (f v) := by
    apply not_causallyRelated_of_timeComponent_eq_of_spatialPart_ne
    · simp [f]
    · rwa [space, space, ne_eq, add_right_inj]
  let a : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 1 1
  have ha : ‖a‖ = 1 := by simp [a]
  have hb : ‖b‖ = 1 := by simp [b]
  refine ⟨f a, f (-a), f b, light _ ha, light _ (by rw [norm_neg, ha]), light _ hb,
    sep _ _ ?_, sep _ _ ?_, sep _ _ ?_⟩
  all_goals
    intro h
    have := congrArg (fun u : EuclideanSpace ℝ (Fin (d + 2)) => u 0) h
    norm_num [a, b] at this

end Vector

end Lorentz
