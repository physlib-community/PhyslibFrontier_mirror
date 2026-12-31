/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Reflection
import Physlib.Relativity.Causality.TimeLike
import PhyslibFrontier.Relativity.LorentzGroup.Boosts.Generalized
/-!

# Vectors related by orthochronous Lorentz transformations

## i. Overview

Orthochronous Lorentz transformations preserve the Minkowski product and the direction of time. In
this module we show that they relate any two spacelike vectors with the same Minkowski square. They
also relate any two future-directed vectors with the same Minkowski square, whether timelike or
lightlike. For example, they relate any two four-momenta of a particle of a given mass.

For timelike vectors the transformation is a boost. Physlib's `LorentzGroup.generalizedBoost` maps
one four-velocity to another, and `LorentzGroup.exists_generalizedBoost_smul_eq` extends this to
timelike vectors with any Minkowski square. This module adds the spacelike and the lightlike
vectors, for which the transformations are products of reflections.

Two timelike vectors can have different Minkowski squares, and so can two spacelike vectors. Then a
dilation, a change of the units of length and time, must be combined with the Lorentz
transformation. We show this at the end of the module.

We also characterize the action of the subgroup fixing a timelike vector. Two vectors are
related by this subgroup exactly when their Minkowski squares and their products with the
fixed vector agree.

The results hold in every dimension of space. For proper orthochronous transformations in `3 + 1`
dimensions, see `PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit`.

## ii. Key results

- `LorentzGroup.exists_isOrthochronous_smul_eq_of_minkowskiProduct_self_neg` : an orthochronous
  Lorentz transformation relates any two spacelike vectors with the same Minkowski square.
- `LorentzGroup.exists_isOrthochronous_smul_eq_of_timeComponent_pos` : an orthochronous Lorentz
  transformation relates any two future-directed vectors with the same Minkowski square, if they
  are timelike or lightlike.
- `LorentzGroup.exists_pos_isOrthochronous_smul_smul_eq_of_minkowskiProduct_self_neg` : an
  orthochronous Lorentz transformation followed by a dilation relates any two spacelike vectors.
- `LorentzGroup.exists_pos_isOrthochronous_smul_smul_eq_of_timeComponent_pos` : an orthochronous
  Lorentz transformation followed by a dilation relates any two future-directed vectors which are
  both timelike or both lightlike.

- `LorentzGroup.exists_isOrthochronous_smul_eq_and_smul_eq_self_iff` : the Lorentz transformations
  fixing a timelike vector relate exactly the vectors with equal Minkowski squares and equal
  Minkowski products with the fixed vector.

## iii. Table of contents

- A. Spacelike vectors
- B. Future-directed vectors
- C. Vectors with different Minkowski squares
- D. The stabilizer of a timelike vector

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

open Lorentz Lorentz.Vector
open ContinuousLinearMap (map_add₂)

namespace LorentzGroup

variable {d : ℕ} {u v : Lorentz.Vector d}

/-!

## A. Spacelike vectors

-/

/-- If two vectors have the same Minkowski square and their difference is spacelike, then an
orthochronous Lorentz transformation maps the first vector to the second. -/
lemma exists_isOrthochronous_smul_eq_of_minkowskiProduct_sub_sub_self_neg
    (huv : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) (hw : ⟪u - v, u - v⟫ₘ < 0) :
    ∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ Λ • u = v :=
  ⟨reflection (u - v) hw.ne, (isOrthochronous_reflection_iff hw.ne).mpr hw,
    reflection_sub_smul huv hw.ne⟩

/-- An orthochronous Lorentz transformation relates any two spacelike vectors with the same
Minkowski square. -/
lemma exists_isOrthochronous_smul_eq_of_minkowskiProduct_self_neg
    (huv : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) (hu : ⟪u, u⟫ₘ < 0) :
    ∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ Λ • u = v := by
  rcases lt_or_ge ⟪u - v, u - v⟫ₘ 0 with h | h
  · exact exists_isOrthochronous_smul_eq_of_minkowskiProduct_sub_sub_self_neg huv h
  have hv : ⟪v, v⟫ₘ < 0 := huv ▸ hu
  obtain ⟨Λ, hΛ, hΛu⟩ := exists_isOrthochronous_smul_eq_of_minkowskiProduct_sub_sub_self_neg
    (u := u) (v := -v) (by rw [minkowskiProduct_neg_neg, huv]) (by
      rw [minkowskiProduct_sub_sub_self] at h ⊢
      rw [minkowskiProduct_neg_neg, map_neg]
      linarith)
  refine ⟨reflection v hv.ne * Λ,
    isOrthochronous_mul ((isOrthochronous_reflection_iff hv.ne).mpr hv) hΛ, ?_⟩
  rw [SemigroupAction.mul_smul, hΛu, Lorentz.Vector.smul_neg, reflection_smul_self, neg_neg]

/-!

## B. Future-directed vectors

-/

/-- If two vectors have the same Minkowski square, are not spacelike, and have a positive Minkowski
product with each other, then an orthochronous Lorentz transformation maps the first vector to the
second. -/
lemma exists_isOrthochronous_smul_eq_of_minkowskiProduct_pos
    (huv : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) (hu : 0 ≤ ⟪u, u⟫ₘ) (hpos : 0 < ⟪u, v⟫ₘ) :
    ∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ Λ • u = v := by
  by_cases h : u - v = 0
  · exact ⟨1, id_isOrthochronous, by rw [one_smul, sub_eq_zero.mp h]⟩
  refine exists_isOrthochronous_smul_eq_of_minkowskiProduct_sub_sub_self_neg huv
    (minkowskiProduct_self_neg_of_timeLike_orthogonal (u := u + v) ?_ h ?_)
  · rw [timeLike_iff_norm_sq_pos, map_add₂, map_add, map_add, minkowskiProduct_symm v u]
    linarith
  · rw [map_add₂, map_sub, map_sub, minkowskiProduct_symm v u, huv]
    ring

/-- An orthochronous Lorentz transformation relates any two future-directed vectors with the same
Minkowski square, if they are timelike or lightlike. -/
lemma exists_isOrthochronous_smul_eq_of_timeComponent_pos
    (huv : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) (hu : 0 ≤ ⟪u, u⟫ₘ) (hut : 0 < u.timeComponent)
    (hvt : 0 < v.timeComponent) : ∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ Λ • u = v := by
  rcases hu.lt_or_eq with htimelike | -
  · obtain ⟨a, b, h⟩ := exists_generalizedBoost_smul_eq huv htimelike hut hvt
    exact ⟨generalizedBoost a b, generalizedBoost_isOrthochronous a b, h⟩
  rcases lt_or_ge 0 ⟪u, v⟫ₘ with hpos | hneg
  · exact exists_isOrthochronous_smul_eq_of_minkowskiProduct_pos huv hu hpos
  let n : Lorentz.Vector d := (2 * u.timeComponent) • basis (Sum.inl 0) - u
  have hn (p : Lorentz.Vector d) : ⟪p, n⟫ₘ = 2 * u.timeComponent * p.timeComponent - ⟪p, u⟫ₘ := by
    rw [map_sub, map_smul, minkowskiProduct_symm p (basis _), minkowskiProduct_basis_inl_left,
      smul_eq_mul]
  have hnn : ⟪n, n⟫ₘ = ⟪u, u⟫ₘ := by
    rw [hn, minkowskiProduct_symm n u, hn, timeComponent_sub, timeComponent_smul,
      timeComponent_basis_sum_inl]
    ring
  obtain ⟨Λ, hΛ, hΛu⟩ := exists_isOrthochronous_smul_eq_of_minkowskiProduct_pos hnn.symm hu
    (by rw [hn]; nlinarith [minkowskiProduct_self_le_timeComponent_sq u])
  obtain ⟨Λ', hΛ', hΛn⟩ := exists_isOrthochronous_smul_eq_of_minkowskiProduct_pos
    (hnn.trans huv) (hnn ▸ hu)
    (by rw [minkowskiProduct_symm, hn, minkowskiProduct_symm]; nlinarith [mul_pos hut hvt])
  exact ⟨Λ' * Λ, isOrthochronous_mul hΛ' hΛ, by rw [SemigroupAction.mul_smul, hΛu, hΛn]⟩

/-!

## C. Vectors with different Minkowski squares

-/

/-- An orthochronous Lorentz transformation followed by a dilation relates any two spacelike
vectors. -/
lemma exists_pos_isOrthochronous_smul_smul_eq_of_minkowskiProduct_self_neg
    (hu : ⟪u, u⟫ₘ < 0) (hv : ⟪v, v⟫ₘ < 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ c • Λ • u = v := by
  obtain ⟨c, hc, hcu⟩ := exists_pos_minkowskiProduct_smul_self_eq (div_pos_of_neg_of_neg hv hu)
  obtain ⟨Λ, hΛ, h⟩ := exists_isOrthochronous_smul_eq_of_minkowskiProduct_self_neg hcu (hcu ▸ hv)
  exact ⟨c, hc, Λ, hΛ, by rw [← h, smul_comm]⟩

/-- An orthochronous Lorentz transformation followed by a dilation relates any two future-directed
vectors which are both timelike or both lightlike. -/
lemma exists_pos_isOrthochronous_smul_smul_eq_of_timeComponent_pos
    (hu : 0 ≤ ⟪u, u⟫ₘ) (hv : 0 ≤ ⟪v, v⟫ₘ) (huv : ⟪u, u⟫ₘ = 0 ↔ ⟪v, v⟫ₘ = 0)
    (hut : 0 < u.timeComponent) (hvt : 0 < v.timeComponent) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ c • Λ • u = v := by
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℝ, 0 < c ∧ ⟪c • u, c • u⟫ₘ = ⟪v, v⟫ₘ := by
    by_cases h0 : ⟪u, u⟫ₘ = 0
    · exact ⟨1, one_pos, by rw [one_smul, h0, huv.mp h0]⟩
    · exact exists_pos_minkowskiProduct_smul_self_eq
        (div_pos (hv.lt_of_ne' (huv.not.mp h0)) (hu.lt_of_ne' h0))
  obtain ⟨Λ, hΛ, h⟩ := exists_isOrthochronous_smul_eq_of_timeComponent_pos hcu (hcu ▸ hv)
    (by rw [timeComponent_smul]; exact mul_pos hc hut) hvt
  exact ⟨c, hc, Λ, hΛ, by rw [← h, smul_comm]⟩

/-!

## D. The stabilizer of a timelike vector

-/

/-- Two vectors are related by an orthochronous Lorentz transformation fixing a timelike vector
exactly when their Minkowski squares and their products with the fixed vector agree. -/
lemma exists_isOrthochronous_smul_eq_and_smul_eq_self_iff {w : Lorentz.Vector d}
    (hw : 0 < ⟪w, w⟫ₘ) :
    (∃ Λ : LorentzGroup d, IsOrthochronous Λ ∧ Λ • u = v ∧ Λ • w = w) ↔
      ⟪u, u⟫ₘ = ⟪v, v⟫ₘ ∧ ⟪w, u⟫ₘ = ⟪w, v⟫ₘ := by
  constructor
  · rintro ⟨Λ, -, rfl, hΛ⟩
    exact ⟨(minkowskiProduct_invariant u u Λ).symm, by
      simpa only [hΛ] using (minkowskiProduct_invariant w u Λ).symm⟩
  rintro ⟨huv, hwu⟩
  by_cases h : u - v = 0
  · exact ⟨1, id_isOrthochronous, by rw [one_smul, sub_eq_zero.mp h], one_smul _ _⟩
  have horth : ⟪w, u - v⟫ₘ = 0 := by rw [map_sub, hwu, sub_self]
  have hn := minkowskiProduct_self_neg_of_timeLike_orthogonal
    (u := w) (by rwa [timeLike_iff_norm_sq_pos]) h horth
  exact ⟨reflection (u - v) hn.ne, (isOrthochronous_reflection_iff hn.ne).mpr hn,
    reflection_sub_smul huv hn.ne, reflection_smul_of_minkowskiProduct_eq_zero hn.ne
      ((minkowskiProduct_symm _ _).trans horth)⟩

end LorentzGroup
