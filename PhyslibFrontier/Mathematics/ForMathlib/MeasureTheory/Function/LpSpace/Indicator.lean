/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
/-!

# Nonzero elements of `Lp`

## i. Overview

An element of `Lp E p μ` is a class of functions that agree almost everywhere. For a nonzero
σ-finite measure, there is a measurable set of finite positive measure. The indicator function of
such a set, with a nonzero value `c`, is not zero almost everywhere. So `Lp E p μ` is nontrivial
whenever the measure is nonzero and σ-finite and `E` is nontrivial. For example, `L²` of the
Lebesgue measure on the real line has nonzero elements.

## ii. Key results

- `MeasureTheory.Lp.instNontrivial` : `Lp E p μ` is nontrivial for a nonzero σ-finite measure and
  a nontrivial space of values.

## iii. Table of contents

- A. Nontriviality of `Lp`

## iv. References

* Wikipedia, Lp space, section Lp spaces and Lebesgue integrals, the space `Lp` as functions up to
  equality almost everywhere.
  <https://en.wikipedia.org/wiki/Lp_space#Lp_spaces_and_Lebesgue_integrals>.
  [ref: wikipedia_lp_space]

-/

@[expose] public section

namespace MeasureTheory

/-!

## A. Nontriviality of `Lp`

-/

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] {p : ENNReal}
  {μ : Measure α}

/-- `Lp E p μ` has a nonzero element when the measure `μ` is nonzero and σ-finite and `E` is
nontrivial. -/
instance Lp.instNontrivial [SigmaFinite μ] [NeZero μ] [Nontrivial E] : Nontrivial (Lp E p μ) := by
  obtain ⟨s, hs, -, hs0, hstop⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ
    (Measure.measure_univ_pos.mpr (NeZero.ne μ))
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  refine ⟨⟨indicatorConstLp p hs hstop.ne c, 0, fun h => hs0.ne' ?_⟩⟩
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [indicatorConstLp_coeFn_mem (p := p) (hs := hs) (hμs := hstop.ne) (c := c),
    Lp.coeFn_zero E p μ] with x hx hx0 hxs
  rw [h] at hx
  exact hc ((hx hxs).symm.trans hx0)

end MeasureTheory
