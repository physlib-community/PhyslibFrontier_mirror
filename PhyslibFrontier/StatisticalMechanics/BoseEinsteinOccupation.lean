/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Instances.NNReal.Lemmas
/-!

# Bose–Einstein occupation numbers

## i. Overview

For a free bosonic mode of energy `ε` at inverse temperature `β`, the dimensionless energy is
`u = β ε`. We use zero chemical potential. The mean occupation number is `1/(exp u - 1)`.
The ratio of the thermal field variance to the vacuum variance is one plus twice this number.

## ii. Key results

- `boseEinsteinOccupation_eq_iff` : the balance equation determines the occupation number.
- `one_add_two_mul_boseEinsteinOccupation` : the variance ratio is `coth (u/2)`.
- `tendsto_boseEinsteinOccupation_atTop` : the occupation vanishes in the cold limit.

## iii. Table of contents

- A. Mean occupation and detailed balance
- B. Thermal fluctuations and the cold limit

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (4) and (12),
  https://arxiv.org/pdf/math-ph/0511030#page=42 and
  https://arxiv.org/pdf/math-ph/0511030#page=43. [ref: derezinski2006]

-/

@[expose] public section

open Filter
open scoped NNReal Topology

/-!

## A. Mean occupation and detailed balance

-/

/-- The Bose–Einstein mean occupation of a mode of dimensionless energy `u` at zero chemical
potential, extended by zero outside the physical range `u > 0`. -/
noncomputable def boseEinsteinOccupation (u : ℝ) : ℝ≥0 :=
  ((Real.exp u - 1)⁻¹).toNNReal

variable {u : ℝ}

lemma coe_boseEinsteinOccupation (hu : 0 < u) :
    (boseEinsteinOccupation u : ℝ) = (Real.exp u - 1)⁻¹ := by
  exact Real.coe_toNNReal _ (inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hu.le)))

/-- Every positive-energy mode has positive mean occupation at positive finite temperature. -/
lemma boseEinsteinOccupation_pos (hu : 0 < u) : 0 < boseEinsteinOccupation u := by
  rw [← NNReal.coe_pos, coe_boseEinsteinOccupation hu]
  exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))

/-- At positive dimensionless energy, the Bose–Einstein occupation is the unique mean occupation
whose ratio to one plus itself equals the Boltzmann factor. -/
lemma boseEinsteinOccupation_eq_iff (hu : 0 < u) (ρ : ℝ≥0) :
    boseEinsteinOccupation u = ρ ↔ (ρ : ℝ) * (Real.exp u - 1) = 1 := by
  rw [← NNReal.coe_inj, coe_boseEinsteinOccupation hu, eq_comm, ← one_div,
    eq_div_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne']

/-- The ratio of the Bose–Einstein mean occupation to one plus that occupation equals the
Boltzmann factor. -/
lemma boseEinsteinOccupation_div_one_add (hu : 0 < u) :
    (boseEinsteinOccupation u : ℝ) / (1 + boseEinsteinOccupation u) = Real.exp (-u) := by
  rw [Real.exp_neg, ← one_div, div_eq_div_iff (by positivity) (Real.exp_pos u).ne']
  linarith [(boseEinsteinOccupation_eq_iff hu _).mp rfl]

/-!

## B. Thermal fluctuations and the cold limit

-/

/-- The ratio of thermal to vacuum field variance for a free bosonic mode is the hyperbolic
cotangent of half its dimensionless energy. -/
lemma one_add_two_mul_boseEinsteinOccupation (hu : 0 < u) :
    1 + 2 * (boseEinsteinOccupation u : ℝ) = Real.coth (u / 2) := by
  have h := (boseEinsteinOccupation_eq_iff hu _).mp rfl
  rw [Real.coth_eq, eq_div_iff (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne']
  apply mul_right_cancel₀ (Real.exp_pos (u / 2)).ne'
  rw [mul_assoc, sub_mul, add_mul (Real.exp _), ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, show u / 2 + u / 2 = u by ring]
  linarith

/-- A mode becomes unoccupied as its dimensionless energy tends to infinity. -/
lemma tendsto_boseEinsteinOccupation_atTop :
    Tendsto boseEinsteinOccupation atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (Real.tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  simpa [Function.comp_def, ← sub_eq_add_neg] using!
    tendsto_real_toNNReal h

/-- The mean occupation of a positive-energy mode vanishes as the temperature tends to zero. -/
lemma tendsto_boseEinsteinOccupation_mul_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β => boseEinsteinOccupation (β * ε)) atTop (𝓝 0) :=
  tendsto_boseEinsteinOccupation_atTop.comp (tendsto_id.atTop_mul_const hε)
