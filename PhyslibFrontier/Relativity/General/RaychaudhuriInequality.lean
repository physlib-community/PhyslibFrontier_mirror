/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
/-!

# Raychaudhuri comparison for converging beams

## i. Overview

The expansion of a twist-free beam of light rays obeys a differential inequality under
null convergence. The dimension in the inequality counts transverse directions, not
spacetime dimensions. We use affine parameters throughout.

We bound the duration of any closed interval on which the expansion stays regular.
The expansion cannot remain finite and
continuous through the predicted focusing time. This alone says nothing about whether
an individual geodesic continues through the focus.

## ii. Key results

- `RaychaudhuriInequality.le_div_sub_add_div` : comparison with the shear-free vacuum solution.
- `RaychaudhuriInequality.lt_sub_div` : bound on regular evolution.
- `RaychaudhuriInequality.tendsto_atBot_of_Ico` : divergence at the limiting time.

## iii. Table of contents

- A. Expansion under null convergence
- B. Focusing time

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Section 3.2, equations (3.6)–(3.7)](https://arxiv.org/pdf/2206.05939#page=12).
  [ref: steinbauer2022singularity]

-/

@[expose] public section

open Set

namespace GeneralRelativity

/-!

## A. Expansion under null convergence

-/

/-- The Raychaudhuri inequality for the expansion `θ` of a beam with `d` transverse
directions on an affine parameter range `s`. Only continuity is needed at the endpoints. -/
structure RaychaudhuriInequality (d : ℕ) (θ : ℝ → ℝ) (s : Set ℝ) : Prop where
  /-- The screen has positive dimension. -/
  dimension_pos : 0 < d
  /-- The expansion is continuous throughout the parameter range. -/
  continuousOn : ContinuousOn θ s
  /-- The expansion is differentiable away from the endpoints. -/
  differentiableOn : DifferentiableOn ℝ θ (interior s)
  /-- The rate of change of expansion is at most that of a shear-free vacuum beam
  with the same expansion and transverse dimension. -/
  deriv_le : ∀ t ∈ interior s, deriv θ t ≤ -(θ t ^ 2) / d

namespace RaychaudhuriInequality

variable {d : ℕ} {θ : ℝ → ℝ} {s u : Set ℝ} {a b : ℝ}

lemma mono (h : RaychaudhuriInequality d θ s) (hu : u ⊆ s) :
    RaychaudhuriInequality d θ u :=
  ⟨h.dimension_pos, h.continuousOn.mono hu, h.differentiableOn.mono (interior_mono hu),
    fun t ht => h.deriv_le t (interior_mono hu ht)⟩

/-- The expansion cannot increase along a beam obeying the Raychaudhuri inequality. -/
lemma antitoneOn (h : RaychaudhuriInequality d θ s) (hs : Convex ℝ s) : AntitoneOn θ s := by
  apply antitoneOn_of_deriv_nonpos hs h.continuousOn h.differentiableOn
  exact fun t ht => (h.deriv_le t ht).trans
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Nat.cast_nonneg _))

/-!

## B. Focusing time

-/

variable (h : RaychaudhuriInequality d θ (Icc a b)) (ha : θ a < 0)

include h ha

/-- An initially converging beam keeps converging while its regular expansion obeys
the Raychaudhuri inequality. -/
lemma neg_of_mem_Icc {t : ℝ} (ht : t ∈ Icc a b) : θ t < 0 :=
  (h.antitoneOn (convex_Icc a b) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans_lt ha

/-- Under the Raychaudhuri inequality for a converging beam, the reciprocal expansion
multiplied by the transverse dimension increases at least as fast as the affine parameter. -/
lemma sub_add_div_le_div (hab : a ≤ b) : b - a + d / θ a ≤ d / θ b := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.dimension_pos
  have hn : ∀ t ∈ Icc a b, θ t ≠ 0 := fun _ ht => (h.neg_of_mem_Icc ha ht).ne
  have hc := continuousOn_const (c := (d : ℝ)) |>.div h.continuousOn hn
  have hdθ := differentiableOn_const (c := (d : ℝ)) |>.div h.differentiableOn
    (fun t ht => hn t (interior_subset ht))
  rw [← le_sub_iff_add_le, ← one_mul (b - a)]
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hdθ ?_ a
    (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  intro t ht
  have htθ := h.differentiableOn.differentiableAt (isOpen_interior.mem_nhds ht)
  rw [((hasDerivAt_const t (d : ℝ)).div htθ.hasDerivAt (hn t (interior_subset ht))).deriv]
  apply (le_div_iff₀ (sq_pos_of_ne_zero (hn t (interior_subset ht)))).mpr
  linarith only [(le_div_iff₀ hd).mp (h.deriv_le t ht)]

/-- Under the Raychaudhuri inequality every closed interval of regular evolution
of an initially converging beam ends strictly before the focusing time of a shear-free
vacuum beam with the same initial expansion and transverse dimension. -/
lemma lt_sub_div (hab : a ≤ b) : b < a - d / θ a := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.dimension_pos
  have hb := h.neg_of_mem_Icc ha (right_mem_Icc.mpr hab)
  linarith only [h.sub_add_div_le_div ha hab, div_neg_of_pos_of_neg hd hb]

/-- Under the Raychaudhuri inequality a converging beam has expansion at most that
of a shear-free vacuum beam with the same initial expansion and transverse dimension. -/
lemma le_div_sub_add_div (hab : a ≤ b) : θ b ≤ d / (b - a + d / θ a) := by
  have hb := h.neg_of_mem_Icc ha (right_mem_Icc.mpr hab)
  have hneg : b - a + d / θ a < 0 := by linarith only [h.lt_sub_div ha hab]
  rw [le_div_iff_of_neg hneg, mul_comm]
  exact (le_div_iff_of_neg hb).mp (h.sub_add_div_le_div ha hab)

omit h in
/-- If an initially converging beam obeys the Raychaudhuri inequality up to the
focusing time predicted by its initial expansion and transverse dimension, its expansion
tends to negative infinity as that time approaches. -/
lemma tendsto_atBot_of_Ico (hi : RaychaudhuriInequality d θ (Ico a (a - d / θ a))) :
    Filter.Tendsto θ (nhdsWithin (a - d / θ a) (Iio (a - d / θ a))) Filter.atBot := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hi.dimension_pos
  have hab : a < a - d / θ a := by linarith only [div_neg_of_pos_of_neg hd ha]
  refine Filter.tendsto_atBot.mpr fun c => ?_
  let m := min c (-1)
  have hm : m < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcut : a - d / θ a + d / m < a - d / θ a :=
    add_lt_of_neg_right _ (div_neg_of_pos_of_neg hd hm)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcut)] with t ht hat hmt
  have ht' : t < a - d / θ a := ht
  have hat' : a < t := hat
  have hmt' : a - d / θ a + d / m < t := hmt
  have hr := hi.mono (u := Icc a t) fun _ hx => ⟨hx.1, hx.2.trans_lt ht'⟩
  refine (hr.le_div_sub_add_div ha hat'.le).trans (le_trans ?_ (min_le_left c (-1)))
  have hneg : t - a + d / θ a < 0 := by linarith only [ht']
  rw [div_le_iff_of_neg hneg, mul_comm, ← div_le_iff_of_neg hm]
  linarith only [hmt']

end RaychaudhuriInequality

end GeneralRelativity
