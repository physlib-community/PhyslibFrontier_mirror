/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.CausalCone
/-!

# Proper time of causal displacements

## i. Overview

In units with light speed one, a causal displacement `v` at an event `x` has proper time
`√(-g.inner x v v)`. Applied to the velocity of a worldline this gives the rate of proper time
per unit parameter. Light rays accumulate no proper time.

In a single tangent space the straight path between two events maximizes proper time among
piecewise straight causal paths with the same time direction. A change of direction gives a
strict loss, even for two distinct light rays. These comparisons are in the flat tangent space,
not between displacements based at different points of a curved spacetime.

## ii. Key results

- `LorentzianMetric.properTime_mul_le_neg_inner` : reverse Cauchy-Schwarz inequality.
- `LorentzianMetric.add_properTime_le_properTime_add` : reverse triangle inequality.
- `LorentzianMetric.add_properTime_eq_properTime_add_iff` : equality on a single ray.
- `LorentzianMetric.sum_properTime_le_properTime_sum` : comparison for a broken path.

## iii. Table of contents

- A. Proper time
- B. Reverse Cauchy-Schwarz inequality
- C. Reverse triangle inequality
- D. Broken paths in the tangent space

## iv. References

* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5,
  Corollary 31 (extended here to causal vectors). [ref: oneill1983semi]

-/

@[expose] public section

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

variable (g : LorentzianMetric I n M) {x : M} {u v w : TangentSpace I x}

/-!

## A. Proper time

-/

/-- The proper time of a causal displacement in the tangent space, extended by zero to
spacelike displacements. -/
noncomputable def properTime (v : TangentSpace I x) : ℝ := √(-g.inner x v v)

lemma properTime_eq (v : TangentSpace I x) : g.properTime v = √(-g.inner x v v) := rfl

lemma properTime_nonneg (v : TangentSpace I x) : 0 ≤ g.properTime v :=
  Real.sqrt_nonneg _

@[simp]
lemma properTime_zero : g.properTime (0 : TangentSpace I x) = 0 := by
  simp [properTime_eq]

lemma continuous_properTime (x : M) : Continuous fun v : TangentSpace I x => g.properTime v :=
  (g.continuous_inner_self x).neg.sqrt

lemma properTime_smul (c : ℝ) (v : TangentSpace I x) :
    g.properTime (c • v) = |c| * g.properTime v := by
  rw [properTime_eq, properTime_eq, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← sq, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

@[simp]
lemma properTime_neg (v : TangentSpace I x) : g.properTime (-v) = g.properTime v := by
  simpa using g.properTime_smul (-1) v

variable {g}

/-- Exactly the timelike displacements have positive proper time. -/
lemma properTime_pos_iff : 0 < g.properTime v ↔ g.IsTimelike v := by
  rw [properTime_eq, Real.sqrt_pos, neg_pos, isTimelike_iff]

lemma IsTimelike.properTime_pos (hv : g.IsTimelike v) : 0 < g.properTime v :=
  properTime_pos_iff.mpr hv

/-- Lightlike displacements have zero proper time. -/
lemma IsNull.properTime_eq_zero (hv : g.IsNull v) : g.properTime v = 0 := by
  rw [properTime_eq, hv.inner_self_eq_zero, neg_zero, Real.sqrt_zero]

lemma IsCausal.properTime_sq (hv : g.IsCausal v) : g.properTime v ^ 2 = -g.inner x v v :=
  Real.sq_sqrt (neg_nonneg.mpr hv.inner_self_nonpos)

lemma IsCausal.properTime_eq_zero_iff (hv : g.IsCausal v) :
    g.properTime v = 0 ↔ g.IsNull v := by
  refine ⟨fun h => hv.resolve_left fun ht => ht.properTime_pos.ne' h, IsNull.properTime_eq_zero⟩

/-- Dividing a timelike displacement by its proper time gives a unit timelike vector. -/
lemma IsTimelike.properTime_inv_smul (hv : g.IsTimelike v) :
    g.properTime ((g.properTime v)⁻¹ • v) = 1 := by
  rw [properTime_smul, abs_of_pos (inv_pos.mpr hv.properTime_pos),
    inv_mul_cancel₀ hv.properTime_pos.ne']

/-!

## B. Reverse Cauchy-Schwarz inequality

-/

lemma IsCausal.properTime_mul_sq (hv : g.IsCausal v) (hw : g.IsCausal w) :
    (g.properTime v * g.properTime w) ^ 2 = g.inner x v v * g.inner x w w := by
  rw [mul_pow, hv.properTime_sq, hw.properTime_sq, neg_mul_neg]

/-- In one causal cone the product of proper times is bounded by the negative scalar product. -/
lemma properTime_mul_le_neg_inner (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hw : w ∈ g.causalCone u) : g.properTime v * g.properTime w ≤ -g.inner x v w := by
  apply le_of_sq_le_sq _
    (neg_nonneg.mpr (inner_nonpos_of_mem_causalCone_of_mem_causalCone hu hv hw))
  rw [hv.1.properTime_mul_sq hw.1, neg_sq]
  exact hv.1.inner_self_mul_inner_self_le_inner_sq w

/-- Equality in reverse Cauchy-Schwarz in a causal cone means the displacements lie on one ray. -/
lemma properTime_mul_eq_neg_inner_iff (hv : v ∈ g.causalCone u) (hw : w ∈ g.causalCone u) :
    g.properTime v * g.properTime w = -g.inner x v w ↔ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  constructor
  · intro h
    apply exists_pos_eq_smul_of_mem_causalCone hv hw
    rcases isCausal_of_mem_causalCone hv with ht | hn
    · apply ht.inner_self_mul_inner_self_eq_inner_sq_iff.mp
      rw [← ht.isCausal.properTime_mul_sq hw.1, h, neg_sq]
    · rw [hn.properTime_eq_zero, zero_mul] at h
      exact hn.isCausal.exists_eq_smul_of_inner_eq_zero hw.1 (neg_eq_zero.mp h.symm)
  · rintro ⟨c, hc, rfl⟩
    rw [properTime_smul, abs_of_pos hc, mul_left_comm, ← sq, hv.1.properTime_sq,
      inner_smul_right, mul_neg]

/-!

## C. Reverse triangle inequality

-/

lemma properTime_add_sq_sub_add_properTime_sq (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hw : w ∈ g.causalCone u) :
    g.properTime (v + w) ^ 2 - (g.properTime v + g.properTime w) ^ 2 =
      2 * (-g.inner x v w - g.properTime v * g.properTime w) := by
  rw [(isCausal_of_mem_causalCone (add_mem_causalCone hu hv hw)).properTime_sq,
    inner_add_add_self, add_sq, hv.1.properTime_sq, hw.1.properTime_sq]
  ring

/-- In a tangent space, two successive causal displacements in the same time direction
accumulate at most the proper time of the straight path between the same endpoints. -/
lemma add_properTime_le_properTime_add (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hw : w ∈ g.causalCone u) : g.properTime v + g.properTime w ≤ g.properTime (v + w) := by
  apply le_of_sq_le_sq _ (g.properTime_nonneg _)
  rw [← sub_nonneg, properTime_add_sq_sub_add_properTime_sq hu hv hw]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (properTime_mul_le_neg_inner hu hv hw))

/-- In a tangent space, two successive causal displacements in the same time direction give
the same total proper time as their sum exactly when they point along the same ray. -/
lemma add_properTime_eq_properTime_add_iff (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hw : w ∈ g.causalCone u) :
    g.properTime v + g.properTime w = g.properTime (v + w) ↔ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  rw [← properTime_mul_eq_neg_inner_iff hv hw]
  have h := properTime_add_sq_sub_add_properTime_sq hu hv hw
  constructor
  · intro he
    rw [he, sub_self] at h
    linarith
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact (add_properTime_le_properTime_add hu hv hw).antisymm
      (le_of_sq_le_sq (sub_eq_zero.mp h).le (add_nonneg (g.properTime_nonneg _)
        (g.properTime_nonneg _)))

/-!

## D. Broken paths in the tangent space

-/

variable {ι : Type*} {s : Finset ι} {f : ι → TangentSpace I x}

lemma add_properTime_le_properTime_add_sum (hu : g.IsTimelike u) (hv : v ∈ g.causalCone u)
    (hf : ∀ i ∈ s, f i ∈ g.causalCone u) :
    g.properTime v + g.properTime (∑ i ∈ s, f i) ≤ g.properTime (v + ∑ i ∈ s, f i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  exact add_properTime_le_properTime_add hu hv (sum_mem_causalCone hu hs hf)

/-- A broken causal path in a tangent space accumulates at most the proper time of its
straight displacement. -/
lemma sum_properTime_le_properTime_sum (hu : g.IsTimelike u)
    (hf : ∀ i ∈ s, f i ∈ g.causalCone u) :
    ∑ i ∈ s, g.properTime (f i) ≤ g.properTime (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ∈ g.causalCone u := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl (ih hs)).trans (add_properTime_le_properTime_add_sum hu
      (hf i (Finset.mem_insert_self _ _)) hs)

/-- In a tangent space, a causal broken path with two segments on different rays accumulates
less proper time than the straight path between its endpoints. -/
lemma sum_properTime_lt_properTime_sum (hu : g.IsTimelike u)
    (hf : ∀ i ∈ s, f i ∈ g.causalCone u) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ f j = c • f i) :
    ∑ k ∈ s, g.properTime (f k) < g.properTime (∑ k ∈ s, f k) := by
  classical
  have hji : j ≠ i := fun e => h ⟨1, one_pos, by rw [e, one_smul]⟩
  have hj' := Finset.mem_erase.mpr ⟨hji, hj⟩
  have hr : ∀ k ∈ (s.erase i).erase j, f k ∈ g.causalCone u :=
    fun k hk => hf k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  have hlt := (add_properTime_le_properTime_add hu (hf i hi) (hf j hj)).lt_of_ne
    (mt (add_properTime_eq_properTime_add_iff hu (hf i hi) (hf j hj)).mp h)
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ _ hj', ← Finset.add_sum_erase _ _ hj', ← add_assoc, ← add_assoc]
  exact (add_lt_add_of_lt_of_le hlt (sum_properTime_le_properTime_sum hu hr)).trans_le
    (add_properTime_le_properTime_add_sum hu (add_mem_causalCone hu (hf i hi) (hf j hj)) hr)

/-- A causal broken path in a tangent space maximizes proper time exactly when all its
segments point along the same ray. -/
lemma sum_properTime_eq_properTime_sum_iff (hu : g.IsTimelike u)
    (hf : ∀ i ∈ s, f i ∈ g.causalCone u) :
    ∑ i ∈ s, g.properTime (f i) = g.properTime (∑ i ∈ s, f i) ↔
      ∀ i ∈ s, ∀ j ∈ s, ∃ c : ℝ, 0 < c ∧ f j = c • f i := by
  constructor
  · intro he i hi j hj
    by_contra h
    exact (sum_properTime_lt_properTime_sum hu hf hi hj h).ne he
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    choose! c hc he using h i hi
    have hs : ∑ j ∈ s, f j = (∑ j ∈ s, c j) • f i := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl he
    rw [hs, properTime_smul, abs_of_nonneg (Finset.sum_nonneg fun j hj => (hc j hj).le),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by
      rw [he j hj, properTime_smul, abs_of_pos (hc j hj)]

end LorentzianMetric

end GeneralRelativity
