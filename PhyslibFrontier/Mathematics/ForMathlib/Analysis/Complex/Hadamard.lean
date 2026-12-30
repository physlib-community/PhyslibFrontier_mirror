/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Boundary values of bounded analytic functions on a strip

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

Uniform approximation on both edges also controls the whole strip. This holds for functions
with values in any complex Banach space, for either ordering of the edge heights.

## ii. Key results

- `Complex.exists_tendstoUniformlyOn_strip` gives uniform convergence on the strip from the
  uniform Cauchy condition on its edges.

- `Complex.eqOn_zero_of_isBounded_strip` : a bounded analytic function on the strip vanishing on
  the real axis vanishes on the strip.
- `Complex.eqOn_of_isBounded_strip` : two bounded analytic functions on the strip that agree on
  the real axis agree on the strip.

## iii. Table of contents

- A. Uniqueness on a strip
- B. Uniform approximation on the two edges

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

/-! ## B. Uniform approximation on the two edges -/

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A common bound on the two edges of a horizontal strip bounds a bounded analytic function
throughout the strip, including when the strip degenerates to a line. -/
lemma norm_le_of_isBounded_strip {f : ℂ → E} {a b C : ℝ}
    (hd : DifferentiableOn ℂ f (im ⁻¹' uIoo a b)) (hc : ContinuousOn f (im ⁻¹' uIcc a b))
    (hb : Bornology.IsBounded (f '' (im ⁻¹' uIcc a b)))
    (ha : ∀ z : ℂ, z.im = a → ‖f z‖ ≤ C) (hb' : ∀ z : ℂ, z.im = b → ‖f z‖ ≤ C)
    {z : ℂ} (hz : z.im ∈ uIcc a b) : ‖f z‖ ≤ C := by
  have hlo : ∀ w : ℂ, w.im = min a b → ‖f w‖ ≤ C := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hhi : ∀ w : ℂ, w.im = max a b → ‖f w‖ ≤ C := by
    rcases le_total a b with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hs : im ⁻¹' uIoo a b ⊆ im ⁻¹' uIcc a b := preimage_mono Ioo_subset_Icc_self
  refine PhragmenLindelof.horizontal_strip ⟨hd, hc.mono (closure_minimal hs
    (isClosed_Icc.preimage continuous_im))⟩ ?_ hlo hhi hz.1 hz.2
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨_, sub_one_lt _, 0, Asymptotics.IsBigO.of_bound D ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self (im ⁻¹' uIoo a b))] with w hw
  simpa using hD (f w) ⟨w, hs hw, rfl⟩

variable [CompleteSpace E]

/-- Uniformly Cauchy boundary values on both edges give uniform convergence on the closed
strip to a bounded continuous function analytic in its interior. -/
lemma exists_tendstoUniformlyOn_strip {F : ℕ → ℂ → E} {a b : ℝ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) (im ⁻¹' uIoo a b))
    (hc : ∀ n, ContinuousOn (F n) (im ⁻¹' uIcc a b))
    (hb : ∀ n, Bornology.IsBounded (F n '' (im ⁻¹' uIcc a b)))
    (he : UniformCauchySeqOn F atTop {z : ℂ | z.im = a ∨ z.im = b}) :
    ∃ f : ℂ → E, DifferentiableOn ℂ f (im ⁻¹' uIoo a b) ∧
      ContinuousOn f (im ⁻¹' uIcc a b) ∧ Bornology.IsBounded (f '' (im ⁻¹' uIcc a b)) ∧
      TendstoUniformlyOn F f atTop (im ⁻¹' uIcc a b) := by
  have h : UniformCauchySeqOn F atTop (im ⁻¹' uIcc a b) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp he _ (half_pos hε)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have hbound := hN m hm n hn
    simp only [dist_eq_norm] at hbound ⊢
    refine lt_of_le_of_lt (norm_le_of_isBounded_strip ((hd m).sub (hd n))
      ((hc m).sub (hc n)) ?_ (fun w hw => (hbound w (Or.inl hw)).le)
      (fun w hw => (hbound w (Or.inr hw)).le) hz) (half_lt_self hε)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb m)
    obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp (hb n)
    refine isBounded_iff_forall_norm_le.mpr ⟨C + D, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC _ ⟨w, hw, rfl⟩) (hD _ ⟨w, hw, rfl⟩))
  let f := fun z => limUnder atTop (fun n => F n z)
  have hu : TendstoUniformlyOn F f atTop (im ⁻¹' uIcc a b) :=
    h.tendstoUniformlyOn_of_tendsto fun _ hz =>
      tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp (h.cauchy_map hz))
  have hs : im ⁻¹' uIoo a b ⊆ im ⁻¹' uIcc a b := preimage_mono Ioo_subset_Icc_self
  refine ⟨f, (hu.mono hs).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hd)
    (isOpen_Ioo.preimage continuous_im),
    hu.continuousOn (Eventually.of_forall hc).frequently, ?_, hu⟩
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb n)
  refine isBounded_iff_forall_norm_le.mpr ⟨1 + C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [← dist_zero_right]
  exact (dist_triangle _ _ _).trans (add_le_add (hn z hz).le (by simpa using hC _ ⟨z, hz, rfl⟩))

end Complex
