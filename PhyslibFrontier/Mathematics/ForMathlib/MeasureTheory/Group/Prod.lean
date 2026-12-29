/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Prod
/-!

# Sets whose translates all meet a given set in a null set

## i. Overview

Let `μ` be a left-invariant, s-finite measure on a measurable group. Suppose every right
translate of a measurable set `s` meets a measurable set `t` in a null set. Integrating the
measure of these intersections over all translations gives `μ s * μ t` by Tonelli's theorem, since
left translations keep the measure. So one of the two sets is null.

## ii. Key results

- `MeasureTheory.measure_eq_zero_or_measure_eq_zero_of_forall_measure_preimage_mul_right_inter` :
  if every right translate of `s` meets `t` in a null set, then `s` or `t` is null.

## iii. Table of contents

- A. Translates meeting a set in a null set

## iv. References

* Wikipedia, Fubini's theorem, section Tonelli's theorem for non-negative measurable functions.
  <https://en.wikipedia.org/wiki/Fubini%27s_theorem#Tonelli's_theorem_for_non-negative_measurable_functions>.
  [ref: wikipedia_fubini_theorem]
* Wikipedia, Haar measure, section Haar's theorem, left-invariant measures on groups.
  <https://en.wikipedia.org/wiki/Haar_measure#Haar's_theorem>.
  [ref: wikipedia_haar_measure]

-/

@[expose] public section

namespace MeasureTheory

open Set

/-!

## A. Translates meeting a set in a null set

-/

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsMulLeftInvariant]

/-- The integral over all right translations of the measure of the intersection of the
translate of a measurable set `s` with a measurable set `t` is the product of their measures. -/
lemma lintegral_measure_preimage_mul_right_inter {s t : Set G} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    ∫⁻ v, μ ((fun u => u * v) ⁻¹' s ∩ t) ∂μ = μ s * μ t := by
  have hm : Measurable (fun p : G × G => s.indicator (fun _ => (1 : ENNReal)) (p.2 * p.1) *
      t.indicator (fun _ => (1 : ENNReal)) p.2) :=
    ((measurable_const.indicator hs).comp (measurable_snd.mul measurable_fst)).mul
      ((measurable_const.indicator ht).comp measurable_snd)
  calc ∫⁻ v, μ ((fun u => u * v) ⁻¹' s ∩ t) ∂μ
      = ∫⁻ v, ∫⁻ u, s.indicator (fun _ => (1 : ENNReal)) (u * v) *
          t.indicator (fun _ => (1 : ENNReal)) u ∂μ ∂μ := by
        refine lintegral_congr fun v => ?_
        rw [← lintegral_indicator_one ((measurable_mul_const v hs).inter ht)]
        refine lintegral_congr fun u => ?_
        by_cases hu : u * v ∈ s <;> by_cases hu' : u ∈ t <;> simp [hu, hu']
    _ = ∫⁻ u, ∫⁻ v, s.indicator (fun _ => (1 : ENNReal)) (u * v) *
          t.indicator (fun _ => (1 : ENNReal)) u ∂μ ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ u, μ s * t.indicator (fun _ => (1 : ENNReal)) u ∂μ := by
        refine lintegral_congr fun u => ?_
        rw [lintegral_mul_const' _ _ (by by_cases hu : u ∈ t <;> simp [hu]),
          lintegral_mul_left_eq_self (fun v => s.indicator (fun _ => (1 : ENNReal)) v) u,
          lintegral_indicator_const hs, one_mul]
    _ = μ s * μ t := by
        rw [lintegral_const_mul _ (measurable_const.indicator ht), lintegral_indicator_const ht,
          one_mul]

/-- If every right translate of a measurable set `s` meets a measurable set `t` in a null set,
then `s` or `t` is null. -/
lemma measure_eq_zero_or_measure_eq_zero_of_forall_measure_preimage_mul_right_inter
    {s t : Set G} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ v, μ ((fun u => u * v) ⁻¹' s ∩ t) = 0) : μ s = 0 ∨ μ t = 0 := by
  rw [← mul_eq_zero, ← lintegral_measure_preimage_mul_right_inter hs ht]
  simp [h]

end MeasureTheory
