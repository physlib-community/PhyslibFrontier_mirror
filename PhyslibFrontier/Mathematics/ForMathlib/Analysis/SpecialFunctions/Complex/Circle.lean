/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!

# The continuous characters of the circle and the difference quotients of its exponential

## i. Overview

The one-dimensional unitary representations of the circle group are the continuous group
homomorphisms from the circle to itself. This file proves that each of them is `w ↦ w ^ n` for an
integer `n`. Mathlib's `Circle` is the unit circle in the complex numbers.

This is used to classify the helicity representations of a massless particle's little group,
where the rotations about the direction of motion form a circle group.

The proof lifts the homomorphism through the covering map `Circle.exp : ℝ → Circle`. The lift is
a continuous additive map `ℝ → ℝ`, hence multiplication by a real number. Since `Circle.exp` has
period `2 π`, this number is an integer.

The file also bounds the difference quotients of `t ↦ Circle.exp (t * θ)` at `t = 0`, for real
numbers `t` and `θ`. Here `I` is the imaginary unit. `Circle.exp (t * θ)` is the complex number
`e^{I t θ}`. The quotient `t⁻¹ * (Circle.exp (t * θ) - 1)` has norm at most `|θ|`. It differs
from its limit `I * θ` by at most `2 |θ|`. These uniform bounds allow dominated convergence for
one-parameter groups of phases.

## ii. Key results

- `Circle.exists_eq_zpow_of_continuous` : every continuous group homomorphism from the circle to
  itself is an integer power.
- `Circle.norm_inv_mul_coe_exp_mul_sub_one_le` : the difference quotient
  `t⁻¹ * (Circle.exp (t * θ) - 1)` has norm at most `|θ|`.
- `Circle.norm_inv_mul_coe_exp_mul_sub_one_sub_le` : it differs from `I * θ` by at most `2 |θ|`.
- `Circle.tendsto_inv_mul_coe_exp_mul_sub_one` : it tends to `I * θ` as `t` tends to zero.

## iii. Table of contents

- A. Continuous homomorphisms of the circle
- B. Difference quotients of the exponential

## iv. References

* Wikipedia contributors, Pontryagin duality, section Examples (the dual group of the circle
  group is the group of integers).
  <https://en.wikipedia.org/wiki/Pontryagin_duality#Examples>. [ref: wikipedia_pontryagin_duality]

-/

@[expose] public section

namespace Circle

/-!

## A. Continuous homomorphisms of the circle

-/

/-- Every continuous group homomorphism from the circle to itself is `w ↦ w ^ n` for an integer
`n`. -/
lemma exists_eq_zpow_of_continuous (f : Circle →* Circle) (hf : Continuous f) :
    ∃ n : ℤ, ∀ w, f w = w ^ n := by
  let g : C(ℝ, Circle) := ⟨fun t => f (exp t), hf.comp exp.continuous⟩
  obtain ⟨F, ⟨hF0, hF⟩, hFu⟩ :=
    isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 (by simp [g])
  have hFexp (t : ℝ) : exp (F t) = f (exp t) := congrFun hF t
  have hadd (s t : ℝ) : F (s + t) = F s + F t := by
    let G : C(ℝ, ℝ) := ⟨fun t => F (s + t) - F s, by fun_prop⟩
    have hG : G = F := hFu G ⟨by simp [G], funext fun t => by
      simp [G, exp_sub, hFexp, exp_add, map_mul, g]⟩
    have := congrArg (fun H : C(ℝ, ℝ) => H t) hG
    simp only [ContinuousMap.coe_mk, G] at this
    linarith
  have hlin (t : ℝ) : F t = t * F 1 := by
    simpa using map_real_smul (AddMonoidHom.mk' F hadd) F.continuous t 1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F (2 * Real.pi) = n * (2 * Real.pi) := by
    rw [← exp_eq_one, hFexp, exp_two_pi, map_one]
  have hF1 : F 1 = n := by
    rw [hlin, mul_comm] at hn
    exact mul_right_cancel₀ (by positivity) hn
  refine ⟨n, fun w => ?_⟩
  obtain ⟨t, rfl⟩ := exp_surjective w
  rw [← hFexp, hlin, hF1, mul_comm, exp_intCast_mul]

/-!

## B. Difference quotients of the exponential

-/

/-- For real numbers `t` and `θ`, the difference quotient `t⁻¹ * (Circle.exp (t * θ) - 1)` has
norm at most `|θ|`. -/
lemma norm_inv_mul_coe_exp_mul_sub_one_le (t θ : ℝ) :
    ‖(t : ℂ)⁻¹ * ((exp (t * θ) : ℂ) - 1)‖ ≤ |θ| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, coe_exp, mul_comm _ Complex.I]
  calc |t|⁻¹ * ‖Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - 1‖
      ≤ |t|⁻¹ * ‖t * θ‖ := by gcongr; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |θ| := by
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 ht), one_mul]

/-- For real numbers `t` and `θ`, the difference quotient `t⁻¹ * (Circle.exp (t * θ) - 1)`
differs from its limit `I * θ` by at most `2 |θ|`, where `I` is the imaginary unit. -/
lemma norm_inv_mul_coe_exp_mul_sub_one_sub_le (t θ : ℝ) :
    ‖(t : ℂ)⁻¹ * ((exp (t * θ) : ℂ) - 1) - Complex.I * θ‖ ≤ 2 * |θ| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [norm_inv_mul_coe_exp_mul_sub_one_le t θ]

/-- For a real number `θ`, the difference quotient `t⁻¹ * (Circle.exp (t * θ) - 1)` tends to
`I * θ` as the nonzero real number `t` tends to zero, where `I` is the imaginary unit. -/
lemma tendsto_inv_mul_coe_exp_mul_sub_one (θ : ℝ) :
    Filter.Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * ((exp (t * θ) : ℂ) - 1)) (nhdsWithin 0 {0}ᶜ)
      (nhds (Complex.I * θ)) := by
  have hd := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((θ : ℂ) * Complex.I)).cexp
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  convert hd using 2 with t
  · rw [coe_exp, Complex.real_smul, id, id, zero_add, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Complex.ofReal_inv]
    push_cast
    ring_nf
  · simp [mul_comm]

end Circle
