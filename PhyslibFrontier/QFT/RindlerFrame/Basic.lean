/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
/-!

# The right Rindler frame

## i. Overview

In one space dimension the right Rindler wedge consists of the events to the right of
both light rays through the origin. We use pairs of real coordinates, time first, and
set the speed of light to one. Each fixed Rindler position `ξ` labels a uniformly
accelerated observer. Rindler time `η` agrees with proper time at `ξ = 0`.

The two null coordinates `x + t` and `x - t` are positive exponentials on this wedge.
Their logarithms recover Rindler time and position. We express the metric by evaluating
the line element on the tangent to an arbitrary parametrized curve.

## ii. Key results

- `RindlerFrame.range_toMinkowski` : the chart covers precisely the right wedge.
- `RindlerFrame.intervalSquared_deriv_toMinkowski` : the conformal form of the metric.

## iii. Table of contents

- A. Coordinates on the right wedge
- B. The line element

## iv. References

* L. C. B. Crispino, A. Higuchi and G. E. A. Matsas, The Unruh effect and its applications,
  [section II.B](https://arxiv.org/pdf/0710.5373#page=6). [ref: crispino2008_unruh]

-/

@[expose] public noncomputable section

open Real

/-- A right Rindler frame with a positive acceleration scale. -/
structure RindlerFrame where
  /-- Proper acceleration at the spatial origin of the frame. -/
  accelerationScale : ℝ
  /-- The observer at the Rindler spatial origin accelerates towards increasing
  Minkowski position. -/
  accelerationScale_pos : 0 < accelerationScale

namespace RindlerFrame

variable (R : RindlerFrame)
local notation "a" => R.accelerationScale

/-!
## A. Coordinates on the right wedge
-/

/-- The right wedge of the Minkowski plane in inertial coordinates. -/
def rightWedge : Set (ℝ × ℝ) := {p | |p.1| < p.2}

lemma mem_rightWedge_iff (p : ℝ × ℝ) :
    p ∈ rightWedge ↔ 0 < p.2 + p.1 ∧ 0 < p.2 - p.1 := by
  simp only [rightWedge, Set.mem_ofPred_eq, abs_lt]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Minkowski time and position of an event given its Rindler time and position. -/
def toMinkowski (q : ℝ × ℝ) : ℝ × ℝ :=
  (exp (a * q.2) / a * sinh (a * q.1), exp (a * q.2) / a * cosh (a * q.1))

/-- At fixed Rindler position, the advanced null coordinate grows exponentially
with Rindler time. -/
lemma snd_add_fst_toMinkowski (q : ℝ × ℝ) :
    (R.toMinkowski q).2 + (R.toMinkowski q).1 = exp (a * (q.2 + q.1)) / a := by
  simp only [toMinkowski, ← mul_add, cosh_add_sinh]
  rw [mul_add, exp_add]
  ring

/-- At fixed Rindler position, the negative of the retarded null coordinate decays
exponentially with Rindler time. -/
lemma snd_sub_fst_toMinkowski (q : ℝ × ℝ) :
    (R.toMinkowski q).2 - (R.toMinkowski q).1 = exp (a * (q.2 - q.1)) / a := by
  simp only [toMinkowski, ← mul_sub, cosh_sub_sinh]
  rw [mul_sub, sub_eq_add_neg, exp_add]
  ring

lemma toMinkowski_mem_rightWedge (q : ℝ × ℝ) : R.toMinkowski q ∈ rightWedge := by
  rw [mem_rightWedge_iff, R.snd_add_fst_toMinkowski, R.snd_sub_fst_toMinkowski]
  exact ⟨div_pos (exp_pos _) R.accelerationScale_pos, div_pos (exp_pos _) R.accelerationScale_pos⟩

/-- Each stationary Rindler observer follows a hyperbola in the Minkowski plane. -/
lemma snd_sq_sub_fst_sq_toMinkowski (q : ℝ × ℝ) :
    (R.toMinkowski q).2 ^ 2 - (R.toMinkowski q).1 ^ 2 = (exp (a * q.2) / a) ^ 2 := by
  simp only [toMinkowski, mul_pow, ← mul_sub, cosh_sq_sub_sinh_sq, mul_one]

/-- Rindler time and position from inertial coordinates, valid inside the right wedge. -/
def fromMinkowski (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := log (a * (p.2 + p.1))
  let v := log (a * (p.2 - p.1))
  ((u - v) / (2 * a), (u + v) / (2 * a))

@[simp]
lemma fromMinkowski_toMinkowski (q : ℝ × ℝ) :
    R.fromMinkowski (R.toMinkowski q) = q := by
  have ha := R.accelerationScale_pos.ne'
  simp only [fromMinkowski, R.snd_add_fst_toMinkowski, R.snd_sub_fst_toMinkowski,
    mul_div_cancel₀ _ ha, log_exp]
  ext <;> field_simp <;> ring

lemma toMinkowski_injective : Function.Injective R.toMinkowski :=
  Function.LeftInverse.injective R.fromMinkowski_toMinkowski

lemma toMinkowski_fromMinkowski {p : ℝ × ℝ} (hp : p ∈ rightWedge) :
    R.toMinkowski (R.fromMinkowski p) = p := by
  obtain ⟨hu, hv⟩ := (mem_rightWedge_iff p).mp hp
  have ha := R.accelerationScale_pos.ne'
  have h₁ := R.snd_add_fst_toMinkowski (R.fromMinkowski p)
  have h₂ := R.snd_sub_fst_toMinkowski (R.fromMinkowski p)
  rw [show a * ((R.fromMinkowski p).2 + (R.fromMinkowski p).1) =
      log (a * (p.2 + p.1)) by simp only [fromMinkowski]; field_simp; ring,
    exp_log (mul_pos R.accelerationScale_pos hu), mul_div_cancel_left₀ _ ha] at h₁
  rw [show a * ((R.fromMinkowski p).2 - (R.fromMinkowski p).1) =
      log (a * (p.2 - p.1)) by simp only [fromMinkowski]; field_simp; ring,
    exp_log (mul_pos R.accelerationScale_pos hv), mul_div_cancel_left₀ _ ha] at h₂
  ext <;> linarith

/-- Rindler coordinates cover exactly the right wedge. -/
lemma range_toMinkowski : Set.range R.toMinkowski = rightWedge := by
  ext p
  exact ⟨by rintro ⟨q, rfl⟩; exact R.toMinkowski_mem_rightWedge q,
    fun hp => ⟨_, R.toMinkowski_fromMinkowski hp⟩⟩

/-!
## B. The line element
-/

/-- The squared Minkowski interval for a displacement in the mostly plus convention. -/
def intervalSquared (v : ℝ × ℝ) : ℝ := -v.1 ^ 2 + v.2 ^ 2

/-- Inertial components of a tangent vector given its Rindler components at an event. -/
def tangent (q v : ℝ × ℝ) : ℝ × ℝ :=
  (exp (a * q.2) * (cosh (a * q.1) * v.1 + sinh (a * q.1) * v.2),
   exp (a * q.2) * (sinh (a * q.1) * v.1 + cosh (a * q.1) * v.2))

lemma hasDerivAt_toMinkowski {η ξ : ℝ → ℝ} {s u v : ℝ}
    (hη : HasDerivAt η u s) (hξ : HasDerivAt ξ v s) :
    HasDerivAt (fun r => R.toMinkowski (η r, ξ r)) (R.tangent (η s, ξ s) (u, v)) s := by
  have h := (hξ.const_mul a).exp.div_const a
  have k := hη.const_mul a
  have ha := R.accelerationScale_pos.ne'
  convert (h.mul k.sinh).prodMk (h.mul k.cosh) using 1
  · rfl
  ext <;> simp only [tangent] <;> field_simp <;> ring

lemma intervalSquared_tangent (q v : ℝ × ℝ) :
    intervalSquared (R.tangent q v) = exp (2 * a * q.2) * intervalSquared v := by
  rw [mul_assoc, two_mul, exp_add]
  simp only [intervalSquared, tangent]
  linear_combination exp (a * q.2) ^ 2 * (-v.1 ^ 2 + v.2 ^ 2) *
    cosh_sq_sub_sinh_sq (a * q.1)

/-- The Minkowski line element in Rindler coordinates differs from the flat coordinate
expression by a position-dependent conformal factor. -/
lemma intervalSquared_deriv_toMinkowski {η ξ : ℝ → ℝ} {s u v : ℝ}
    (hη : HasDerivAt η u s) (hξ : HasDerivAt ξ v s) :
    intervalSquared (deriv (fun r => R.toMinkowski (η r, ξ r)) s) =
      exp (2 * a * ξ s) * (-u ^ 2 + v ^ 2) := by
  rw [(R.hasDerivAt_toMinkowski hη hξ).deriv, R.intervalSquared_tangent]
  rfl

end RindlerFrame
