/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Hom.Basic
/-!

# Finite interpolation by increasing bijections

## i. Overview

In a linearly ordered field an increasing bijection can move any point above a given
threshold to any other point above it while fixing the whole lower ray. Consequently,
finite families with identical pairwise comparisons agree up to an order automorphism.
The families may contain repetitions.

## ii. Key results

- `OrderIso.exists_apply_eq_and_eqOn_Iic` : a point above a threshold can move freely
  above it under order automorphisms fixing the lower ray.
- `OrderIso.exists_forall_apply_eq_iff_le_iff_le` : an order automorphism matches two
  finite families in a linearly ordered field exactly when all comparisons agree.

## iii. Table of contents

- A. Fixing a lower ray
- B. Interpolation on finite families

## iv. References

-/

@[expose] public section

namespace OrderIso

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-!

## A. Fixing a lower ray

-/

lemma exists_apply_eq_and_eqOn_Iic {a x y : K} (hx : a < x) (hy : a < y) :
    ∃ f : K ≃o K, f x = y ∧ Set.EqOn f id (Set.Iic a) := by
  let c := (y - a) / (x - a)
  have hc : 0 < c := div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
  let g := fun z => if z ≤ a then z else c * (z - a) + a
  have hg (z : K) (hz : a < z) : a < c * (z - a) + a :=
    lt_add_of_pos_left _ (mul_pos hc (sub_pos.mpr hz))
  have hm : StrictMono g := by
    intro u v huv
    dsimp only [g]
    split_ifs with hu hv hv
    · exact huv
    · exact hu.trans_lt (hg v (not_le.mp hv))
    · exact (hu (huv.le.trans hv)).elim
    · exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right huv _) hc) _
  have hs : Function.Surjective g := by
    intro z
    by_cases hz : z ≤ a
    · exact ⟨z, ite_eq_left hz⟩
    · have h : a < (z - a) / c + a :=
        lt_add_of_pos_left _ (div_pos (sub_pos.mpr (not_le.mp hz)) hc)
      refine ⟨(z - a) / c + a, ?_⟩
      simp only [g, ite_eq_right h.not_ge, add_sub_cancel_right, mul_div_cancel₀ _ hc.ne',
        sub_add_cancel]
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono g hm) hs, ?_,
    fun _ hz => ite_eq_left hz⟩
  suffices g x = y from this
  simp only [g, ite_eq_right hx.not_ge, c, div_mul_cancel₀ _ (sub_pos.mpr hx).ne', sub_add_cancel]

/-!

## B. Interpolation on finite families

-/

lemma exists_forall_mem_apply_eq_of_le_iff_le {x y : ι → K}
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) (s : Finset ι) :
    ∃ f : K ≃o K, ∀ i ∈ s, f (x i) = y i := by
  classical
  induction s using Finset.induction_on_max_value x with
  | empty => exact ⟨OrderIso.refl _, by simp⟩
  | insert i s _ hi ih =>
    obtain ⟨f, hf⟩ := ih
    suffices ∃ g : K ≃o K, g (f (x i)) = y i ∧ ∀ j ∈ s, g (y j) = y j by
      obtain ⟨g, hg, hfix⟩ := this
      refine ⟨f.trans g, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hg
      · rw [trans_apply, hf j hj, hfix j hj]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · obtain ⟨a, ha⟩ := exists_lt (min (f (x i)) (y i))
      obtain ⟨g, hg, -⟩ :=
        exists_apply_eq_and_eqOn_Iic (lt_min_iff.mp ha).1 (lt_min_iff.mp ha).2
      exact ⟨g, hg, by simp⟩
    obtain ⟨k, hk, hmax⟩ := s.exists_max_image y hs
    rcases (hi k hk).eq_or_lt with he | hl
    · have hy := le_antisymm ((h k i).mp he.le) ((h i k).mp he.ge)
      exact ⟨OrderIso.refl _, by rw [← he, ← hy]; exact hf k hk, fun _ _ => rfl⟩
    have hx : y k < f (x i) := (hf k hk) ▸ f.strictMono hl
    have hy : y k < y i := not_le.mp (fun h' => hl.not_ge ((h i k).mpr h'))
    obtain ⟨g, hg, hfix⟩ := exists_apply_eq_and_eqOn_Iic hx hy
    exact ⟨g, hg, fun j hj => hfix (hmax j hj)⟩

lemma exists_forall_apply_eq_iff_le_iff_le [Finite ι] {x y : ι → K} :
    (∃ f : K ≃o K, ∀ i, f (x i) = y i) ↔ ∀ i j, x i ≤ x j ↔ y i ≤ y j := by
  constructor
  · rintro ⟨f, hf⟩ i j
    rw [← hf, ← hf, map_le_map_iff]
  · intro h
    let := Fintype.ofFinite ι
    obtain ⟨f, hf⟩ := exists_forall_mem_apply_eq_of_le_iff_le h Finset.univ
    exact ⟨f, fun i => hf i (Finset.mem_univ i)⟩

lemma exists_forall_eq_prodCongr_apply_iff [Finite ι] {x y : ι → K × K} :
    (∃ f g : K ≃o K, ∀ i, y i = (f.prodCongr g) (x i)) ↔
      (∀ i j, (x i).1 ≤ (x j).1 ↔ (y i).1 ≤ (y j).1) ∧
      (∀ i j, (x i).2 ≤ (x j).2 ↔ (y i).2 ≤ (y j).2) := by
  rw [← exists_forall_apply_eq_iff_le_iff_le (x := fun i => (x i).1) (y := fun i => (y i).1),
    ← exists_forall_apply_eq_iff_le_iff_le (x := fun i => (x i).2) (y := fun i => (y i).2)]
  constructor
  · rintro ⟨f, g, h⟩
    exact ⟨⟨f, fun i => congrArg Prod.fst (h i).symm⟩,
      ⟨g, fun i => congrArg Prod.snd (h i).symm⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    exact ⟨f, g, fun i => Prod.ext (hf i).symm (hg i).symm⟩

end OrderIso
