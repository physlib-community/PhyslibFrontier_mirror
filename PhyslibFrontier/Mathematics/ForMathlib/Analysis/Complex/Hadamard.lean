/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard

/-!
# Bounded analytic functions on a strip vanishing on the real axis

## i. Overview

A function analytic on a connected open set is determined by its values on any set with an
accumulation point inside. This file proves a version for a horizontal strip, where the values are
only given on one edge. Take the strip of complex numbers whose imaginary part lies between `0`
and `a`. It lies below the real axis for negative `a`. Let `f` be bounded and continuous on this
strip, analytic inside it, and zero on the real axis. Then `f` vanishes on the whole strip.

The proof applies Hadamard's three-lines theorem to `f`. Rotated by a quarter turn, the strip is a
vertical strip, with the real axis as one of its edges. There the bound on `f` is zero, so the
three-lines theorem bounds `f` by zero inside the strip. Continuity then gives zero on the other
edge too.

## ii. Key results

- `Complex.eqOn_zero_of_isBounded_strip` : a bounded analytic function on the strip vanishing on
  the real axis vanishes on the strip.
- `Complex.eqOn_of_isBounded_strip` : two bounded analytic functions on the strip that agree on
  the real axis agree on the strip.

## iii. Table of contents

- A. Uniqueness on a strip

## iv. References

* Wikipedia contributors, Hadamard three-lines theorem, statement.
  <https://en.wikipedia.org/wiki/Hadamard_three-lines_theorem>.
  [ref: wikipedia_hadamard_three_lines]
-/

@[expose] public section

namespace Complex

open Set

/-! ## A. Uniqueness on a strip -/

/-- A bounded continuous function on the strip `0 ≤ Im z ≤ a`, with `0 < a`, that is analytic
inside the strip and zero on the real axis vanishes on the strip. -/
lemma eqOn_zero_of_isBounded_strip_of_pos {f : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hd : DifferentiableOn ℂ f (im ⁻¹' Ioo 0 a)) (hc : ContinuousOn f (im ⁻¹' Icc 0 a))
    (hb : Bornology.IsBounded (f '' (im ⁻¹' Icc 0 a))) (h₀ : ∀ x : ℝ, f x = 0) :
    EqOn f 0 (im ⁻¹' Icc 0 a) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  have hI : MapsTo (fun w : ℂ => I * w) (re ⁻¹' Icc 0 a) (im ⁻¹' Icc 0 a) := fun w hw => by
    simpa using hw
  have hzero : EqOn f 0 (im ⁻¹' Ico 0 a) := by
    intro z hz
    have hz' : (-I * z).re = z.im := by simp
    have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z := -I * z)
      (f := fun w => f (I * w)) (a := 0) (b := M) ha
      (show (-I * z).re ∈ Icc 0 a by rw [hz']; exact Ico_subset_Icc_self hz)
      ⟨hd.comp ((differentiable_id.const_mul I).differentiableOn) fun w hw => by
        simpa [HadamardThreeLines.verticalStrip] using hw, ?_⟩
      ⟨M, ?_⟩ (fun w hw => ?_) (fun w hw => hM _ ⟨_, hI (by simp_all [ha.le]), rfl⟩)
    · have hθ : 1 - ((-I * z).re - 0) / (a - 0) ≠ 0 := by
        rw [hz', sub_zero, sub_zero, sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq ha.ne']
        exact hz.2.ne
      rw [Real.zero_rpow hθ, zero_mul] at h
      simpa [← mul_assoc] using h
    · rw [HadamardThreeLines.verticalStrip, closure_preimage_re, closure_Ioo ha.ne]
      exact hc.comp (continuousOn_const.mul continuousOn_id) hI
    · rintro _ ⟨w, hw, rfl⟩
      exact hM _ ⟨_, hI hw, rfl⟩
    · have hw' : I * w = ((-w.im : ℝ) : ℂ) := by
        apply ext <;> simp_all
      simp only [hw', h₀, norm_zero, le_refl]
  refine hzero.of_subset_closure hc continuousOn_const (preimage_mono Ico_subset_Icc_self) ?_
  rw [closure_preimage_im, closure_Ico ha.ne]

/-- A bounded continuous function on the strip of complex numbers whose imaginary part lies
between `0` and `a`, analytic inside the strip and zero on the real axis, vanishes on the strip. -/
lemma eqOn_zero_of_isBounded_strip {f : ℂ → ℂ} {a : ℝ}
    (hd : DifferentiableOn ℂ f (im ⁻¹' uIoo 0 a)) (hc : ContinuousOn f (im ⁻¹' uIcc 0 a))
    (hb : Bornology.IsBounded (f '' (im ⁻¹' uIcc 0 a))) (h₀ : ∀ x : ℝ, f x = 0) :
    EqOn f 0 (im ⁻¹' uIcc 0 a) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [uIoo_of_ge ha.le] at hd
    rw [uIcc_of_ge ha.le] at hc hb ⊢
    have hneg : MapsTo (fun z : ℂ => -z) (im ⁻¹' Icc 0 (-a)) (im ⁻¹' Icc a 0) := fun z hz => by
      simp only [mem_preimage, neg_im, mem_Icc] at hz ⊢
      constructor <;> linarith [hz.1, hz.2]
    have h := eqOn_zero_of_isBounded_strip_of_pos (f := fun z => f (-z)) (neg_pos.mpr ha)
      (hd.comp (differentiableOn_neg _) fun z hz => by
        simp only [mem_preimage, neg_im, mem_Ioo] at hz ⊢
        constructor <;> linarith [hz.1, hz.2])
      (hc.comp continuousOn_neg hneg) (hb.subset (image_subset_iff.mpr fun z hz => ⟨-z, hneg hz,
        rfl⟩)) (fun x => by simpa using h₀ (-x))
    intro z hz
    simpa using h (x := -z) (by
      simp only [mem_preimage, neg_im, mem_Icc] at hz ⊢
      constructor <;> linarith [hz.1, hz.2])
  · intro z hz
    have : z = (z.re : ℂ) := ext rfl (by simpa using hz)
    rw [this, h₀, Pi.zero_apply]
  · rw [uIoo_of_le ha.le] at hd
    rw [uIcc_of_le ha.le] at hc hb ⊢
    exact eqOn_zero_of_isBounded_strip_of_pos ha hd hc hb h₀

/-- Two bounded continuous functions on the strip of complex numbers whose imaginary part lies
between `0` and `a`, analytic inside the strip and equal on the real axis, are equal on the
strip. -/
lemma eqOn_of_isBounded_strip {f g : ℂ → ℂ} {a : ℝ}
    (hfd : DifferentiableOn ℂ f (im ⁻¹' uIoo 0 a)) (hfc : ContinuousOn f (im ⁻¹' uIcc 0 a))
    (hfb : Bornology.IsBounded (f '' (im ⁻¹' uIcc 0 a)))
    (hgd : DifferentiableOn ℂ g (im ⁻¹' uIoo 0 a)) (hgc : ContinuousOn g (im ⁻¹' uIcc 0 a))
    (hgb : Bornology.IsBounded (g '' (im ⁻¹' uIcc 0 a))) (h₀ : ∀ x : ℝ, f x = g x) :
    EqOn f g (im ⁻¹' uIcc 0 a) := by
  have hb : Bornology.IsBounded ((f - g) '' (im ⁻¹' uIcc 0 a)) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hfb
    obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hgb
    refine isBounded_iff_forall_norm_le.mpr ⟨C + D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC _ ⟨z, hz, rfl⟩) (hD _ ⟨z, hz, rfl⟩))
  intro z hz
  exact sub_eq_zero.mp (eqOn_zero_of_isBounded_strip (hfd.sub hgd) (hfc.sub hgc) hb
    (fun x => sub_eq_zero.mpr (h₀ x)) hz)

end Complex
