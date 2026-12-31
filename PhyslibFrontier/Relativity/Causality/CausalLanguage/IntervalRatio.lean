/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslation
public import PhyslibFrontier.SpaceAndTime.SpaceTime.IntervalRatio
import PhyslibFrontier.Relativity.LorentzGroup.Orthochronous.Orbit
/-!

# An inertial observer and a third event

## i. Overview

Two successive events on an inertial worldline specify both a rest frame up to spatial
rotations and reflections and a unit of time. Measure the signed squared intervals from each
of these events to a third event in units of the squared proper time between the first two.
The two resulting numbers determine the triple up to a causal automorphism in any spatial
dimension. In particular, every causal formula about the triple depends only on these numbers.
This does not assert that every condition on the two numbers is expressible by a formula.

In at least two spatial dimensions the converse holds for automorphisms. By the
Alexandrov-Zeeman theorem every causal automorphism preserves both numbers. In particular,
equality of the two numbers is invariant. This is the condition for the third event to be
simultaneous with the midpoint of the segment in the observer's rest frame.

## ii. Key results

- `SpaceTime.exists_map_triple_of_intervalRatio_eq` : matching both interval ratios suffices
  to relate two observer triples by a causal automorphism in every spatial dimension.
- `SpaceTime.realize_triple_iff_of_intervalRatio_eq` : causal formulas about two successive
  events on an inertial worldline and a third event depend only on the two interval ratios.
- `SpaceTime.exists_map_triple_iff_intervalRatio_eq` : in at least two spatial dimensions
  the two interval ratios classify observer triples up to causal automorphisms.
- `SpaceTime.minkowskiProduct_sub_half_smul_map_eq_zero_iff` : in at least two spatial dimensions
  causal automorphisms preserve observer-relative simultaneity with the midpoint.

## iii. Table of contents

- A. Squared intervals in observer units
- B. Transformations fixing the observer
- C. Comparing observers
- D. Invariants in at least two spatial dimensions

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2, Theorem 4,
  for the Alexandrov-Zeeman theorem.
  <https://arxiv.org/pdf/math-ph/0602018#page=30>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Lorentz.Vector

namespace SpaceTime

variable {d : ℕ} {p q x y p' q' x' : SpaceTime d}

/-!

## A. Squared intervals in observer units

-/

/-- Changing inertial frames and rescaling units preserves the ratio of squared intervals. -/
lemma intervalRatio_dilationLorentzTranslation {c : ℝ} (hc : 0 < c) {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) (a p q x : SpaceTime d) :
    intervalRatio (dilationLorentzTranslation hc hΛ a p) (dilationLorentzTranslation hc hΛ a q)
      (dilationLorentzTranslation hc hΛ a x) = intervalRatio p q x := by
  rw [intervalRatio_eq_div, intervalRatio_eq_div,
    minkowskiProduct_dilationLorentzTranslation_sub_self,
    minkowskiProduct_dilationLorentzTranslation_sub_self,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

/-!

## B. Transformations fixing the observer

-/

/-- If two events have the same signed squared interval to each endpoint of a timelike
segment, an orthochronous Poincaré transformation fixing both endpoints maps one event to
the other. -/
lemma exists_dilationLorentzTranslation_one_fixing_pair_of_intervalRatio_eq
    (h : q ∈ interiorFutureLightCone p) (hp : intervalRatio p q x = intervalRatio p q y)
    (hq : intervalRatio q p x = intervalRatio q p y) :
    ∃ (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d),
      dilationLorentzTranslation one_pos hΛ a p = p ∧
      dilationLorentzTranslation one_pos hΛ a q = q ∧
      dilationLorentzTranslation one_pos hΛ a x = y := by
  have hn := (mem_interiorFutureLightCone_iff.mp h).1
  obtain ⟨Λ, hΛ, hx, hq⟩ :=
    (LorentzGroup.exists_isOrthochronous_smul_eq_and_smul_eq_self_iff hn).mpr
      ⟨(intervalRatio_eq_iff_of_minkowskiProduct_ne_zero hn.ne').mp hp,
        minkowskiProduct_eq_of_intervalRatio_eq h hp hq⟩
  rw [Lorentz.Vector.smul_sub] at hx hq
  refine ⟨Λ, hΛ, p - Λ • p, ?_, ?_, ?_⟩ <;>
    rw [dilationLorentzTranslation_apply, one_smul]
  · abel
  · rw [← sub_add_cancel (Λ • q) (Λ • p), hq]; abel
  · rw [← sub_add_cancel (Λ • x) (Λ • p), hx]; abel

/-!

## C. Comparing observers

-/

/-- A causal automorphism relates two triples if the signed squared intervals from two
successive events on each inertial observer's worldline to the third event agree in units of
the squared proper time between that observer's two events. -/
lemma exists_map_triple_of_intervalRatio_eq (h : q ∈ interiorFutureLightCone p)
    (h' : q' ∈ interiorFutureLightCone p') (hp : intervalRatio p q x = intervalRatio p' q' x')
    (hq : intervalRatio q p x = intervalRatio q' p' x') :
    ∃ g : SpaceTime d ≃[Language.causal] SpaceTime d, g p = p' ∧ g q = q' ∧ g x = x' := by
  obtain ⟨hu, ht⟩ := mem_interiorFutureLightCone_iff.mp h
  obtain ⟨hv, ht'⟩ := mem_interiorFutureLightCone_iff.mp h'
  obtain ⟨c, hc, Λ, hΛ, he⟩ :=
    LorentzGroup.exists_pos_isOrthochronous_smul_smul_eq_of_timeComponent_pos
      hu.le hv.le (iff_of_false hu.ne' hv.ne') ht ht'
  let a := p' - c • Λ • p
  let f := dilationLorentzTranslation hc hΛ a
  have fp : f p = p' := add_sub_cancel _ _
  have fq : f q = q' := by
    rw [Lorentz.Vector.smul_sub, _root_.smul_sub] at he
    exact (show f q = c • Λ • q - c • Λ • p + p' by dsimp [f, a]; abel).trans
      (by rw [he, sub_add_cancel])
  have hf (u v : SpaceTime d) : intervalRatio (f u) (f v) (f x) = intervalRatio u v x :=
    intervalRatio_dilationLorentzTranslation hc hΛ a u v x
  obtain ⟨R, hR, b, bp, bq, bx⟩ :=
    exists_dilationLorentzTranslation_one_fixing_pair_of_intervalRatio_eq (x := f x) (y := x') h'
      (by rw [← hp, ← hf p q, fp, fq]) (by rw [← hq, ← hf q p, fp, fq])
  exact ⟨dilationLorentzTranslation one_pos hR b * f, by rw [Equiv.mul_apply, fp, bp],
    by rw [Equiv.mul_apply, fq, bq], bx⟩

/-- Every causal formula about two successive events on an inertial observer's worldline
and a third event depends only on the signed squared intervals from the observer's two events
to the third, measured in units of the squared proper time between the observer's events. -/
lemma realize_triple_iff_of_intervalRatio_eq (φ : Language.causal.Formula (Fin 3))
    (h : q ∈ interiorFutureLightCone p) (h' : q' ∈ interiorFutureLightCone p')
    (hp : intervalRatio p q x = intervalRatio p' q' x')
    (hq : intervalRatio q p x = intervalRatio q' p' x') :
    φ.Realize ![p, q, x] ↔ φ.Realize ![p', q', x'] := by
  obtain ⟨g, rfl, rfl, rfl⟩ := exists_map_triple_of_intervalRatio_eq h h' hp hq
  have hv : g ∘ ![p, q, x] = ![g p, g q, g x] := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, StrongHomClass.realize_formula]

/-!

## D. Invariants in at least two spatial dimensions

-/

/-- In at least two spatial dimensions every causal automorphism preserves ratios of squared
intervals. -/
lemma intervalRatio_map (g : SpaceTime (d + 2) ≃[Language.causal] SpaceTime (d + 2))
    (p q x : SpaceTime (d + 2)) : intervalRatio (g p) (g q) (g x) = intervalRatio p q x := by
  obtain ⟨c, hc, Λ, hΛ, a, rfl⟩ := alexandrov_zeeman_theorem g
  exact intervalRatio_dilationLorentzTranslation hc hΛ a p q x

/-- In at least two spatial dimensions a causal automorphism relates two triples exactly
when the signed squared intervals from two successive events on each inertial observer's
worldline to the third event agree in units of the squared proper time between that
observer's two events. -/
lemma exists_map_triple_iff_intervalRatio_eq {p q x p' q' x' : SpaceTime (d + 2)}
    (h : q ∈ interiorFutureLightCone p) (h' : q' ∈ interiorFutureLightCone p') :
    (∃ g : SpaceTime (d + 2) ≃[Language.causal] SpaceTime (d + 2),
      g p = p' ∧ g q = q' ∧ g x = x') ↔
    intervalRatio p q x = intervalRatio p' q' x' ∧
      intervalRatio q p x = intervalRatio q' p' x' := by
  constructor
  · rintro ⟨g, rfl, rfl, rfl⟩
    exact ⟨(intervalRatio_map g p q x).symm, (intervalRatio_map g q p x).symm⟩
  exact fun ⟨hp, hq⟩ => exists_map_triple_of_intervalRatio_eq h h' hp hq

/-- In at least two spatial dimensions causal automorphisms preserve simultaneity with the
midpoint of a timelike segment relative to the corresponding inertial observer. -/
lemma minkowskiProduct_sub_half_smul_map_eq_zero_iff
    (g : SpaceTime (d + 2) ≃[Language.causal] SpaceTime (d + 2))
    {p q : SpaceTime (d + 2)} (h : q ∈ interiorFutureLightCone p) (x : SpaceTime (d + 2)) :
    ⟪g q - g p, g x - g p - (1 / 2 : ℝ) • (g q - g p)⟫ₘ = 0 ↔
      ⟪q - p, x - p - (1 / 2 : ℝ) • (q - p)⟫ₘ = 0 := by
  rw [← intervalRatio_eq_iff_minkowskiProduct_eq_zero h,
    ← intervalRatio_eq_iff_minkowskiProduct_eq_zero ((map_mem_interiorFutureLightCone_iff g).mpr h),
    intervalRatio_map, intervalRatio_map]

end SpaceTime
