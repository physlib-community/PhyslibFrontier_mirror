/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
/-!

# Additive maps of the real numbers which are positive on positive numbers

## i. Overview

An additive map from the real numbers to themselves need not be linear: without further conditions
there are wild solutions of Cauchy's functional equation. If the map is continuous, Mathlib's
`map_real_smul` shows that it is linear. In this module we show the same when the map sends positive
numbers to positive numbers. No continuity is needed.

This is used in the proof of the theorem of Alexandrov and Zeeman. It says that, with at least two
dimensions of space, every bijection of Minkowski spacetime which preserves cause and effect in both
directions is an orthochronous Lorentz transformation followed by a dilation and a translation.
There the causal order gives positivity, but not continuity.

## ii. Key results

- `AddMonoidHom.apply_eq_mul_apply_one_of_pos` : an additive map of the real numbers which is
  positive on positive numbers is multiplication by its value at `1`.

## iii. Table of contents

- A. Additive maps which are positive on positive numbers

## iv. References

* Wikipedia contributors, Cauchy's functional equation, the introduction. It states that an
  additive map of the real numbers which is monotonic on an interval is linear.
  <https://en.wikipedia.org/wiki/Cauchy%27s_functional_equation>.
  [ref: wikipedia_cauchy_functional_equation]
* Wikipedia contributors, Cauchy's functional equation, section "Existence of nonlinear solutions
  over the real numbers". It gives additive maps which are not linear.
  <https://en.wikipedia.org/wiki/Cauchy%27s_functional_equation#Existence_of_nonlinear_solutions_over_the_real_numbers>.
  [ref: wikipedia_cauchy_functional_equation]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace AddMonoidHom

/-!

## A. Additive maps which are positive on positive numbers

-/

/-- An additive map of the real numbers which sends positive numbers to positive numbers is
multiplication by its value at `1`. -/
lemma apply_eq_mul_apply_one_of_pos (φ : ℝ →+ ℝ) (h : ∀ s, 0 < s → 0 < φ s) (s : ℝ) :
    φ s = s * φ 1 := by
  have hq (q : ℚ) : φ q = q * φ 1 := by simpa using map_ratCast_smul φ ℝ ℝ q 1
  have hk := h 1 one_pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hs | hs
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((div_lt_iff₀ hk).mpr hs)
    have h' := h _ (sub_pos.mpr hq2)
    rw [map_sub, hq, sub_pos] at h'
    rw [div_lt_iff₀ hk] at hq1
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((lt_div_iff₀ hk).mpr hs)
    have h' := h _ (sub_pos.mpr hq1)
    rw [map_sub, hq, sub_pos] at h'
    rw [lt_div_iff₀ hk] at hq2
    linarith

end AddMonoidHom
