/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.ODE.Gronwall
/-!

# Uniqueness for the linear equation `f' = w f`

## i. Overview

A solution of `f' = w f` that vanishes at one point vanishes everywhere. Mathlib derives this from
Grönwall's inequality to the right of the point. Here it is shown on both sides of the point, by
following the solution along the segment that starts there.

## ii. Key results

- `eq_zero_of_hasDerivAt_smul_self` : a solution of `f' = w f` that vanishes at one end of an
  interval vanishes at the other end.

## iii. Table of contents

- A. Uniqueness on an unordered interval

## iv. References

* T. H. Gronwall, Note on the derivatives with respect to a parameter of the solutions of a system
  of differential equations, Ann. of Math. 20 (1919), 292–296, the lemma at the start of section 2,
  p. 293, inequalities (6) and (7). This is where the inequality first appears, in integral form.
  <https://www.jstor.org/stable/1967124?seq=2>. [ref: gronwall_1919]
* J. H. Hubbard and B. H. West, Differential Equations: A Dynamical Systems Approach, Ordinary
  Differential Equations, Chapter 4, Section 4.5. There the form of Grönwall's inequality that
  Mathlib proves, and that is used here, is called the Fundamental Inequality.
  <https://doi.org/10.1007/978-1-4612-0937-9_5>. [ref: hubbard_west_ode]
* Wikipedia contributors, Grönwall's inequality, section Differential form (a function whose rate
  of growth is bounded by a multiple of itself grows at most exponentially).
  <https://en.wikipedia.org/wiki/Gr%C3%B6nwall%27s_inequality#Differential_form>.
  [ref: wikipedia_gronwalls_inequality]

-/

@[expose] public section

/-!

## A. Uniqueness on an unordered interval

-/

open Set

/-- A solution of `f' = w f` between `a` and `b`, with `w` continuous, that vanishes at `a` also
  vanishes at `b`. The point `b` may lie on either side of `a`. -/
lemma eq_zero_of_hasDerivAt_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {w : ℝ → ℝ} {a b : ℝ} (hw : ContinuousOn w (uIcc a b))
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (w x • f x) x) (ha : f a = 0) : f b = 0 := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hw
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ uIcc a b := fun t ht => by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (AffineMap.lineMap a b t))
      ((b - a) • w (AffineMap.lineMap a b t) • f (AffineMap.lineMap a b t)) t := fun t ht =>
    (hf _ (hmem t ht)).scomp t AffineMap.hasDerivAt_lineMap
  simpa using eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |b - a| * K)
    (HasDerivAt.continuousOn hderiv)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simpa using ha)
    (fun t ht => by
      rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_eq_abs (b - a)]
      gcongr
      exact hK _ (hmem t (Ico_subset_Icc_self ht))) 1 (right_mem_Icc.2 zero_le_one)
