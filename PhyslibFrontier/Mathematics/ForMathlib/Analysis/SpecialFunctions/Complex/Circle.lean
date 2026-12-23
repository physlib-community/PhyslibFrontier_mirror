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
/-!

# The continuous characters of the circle

## i. Overview

The one-dimensional unitary representations of the circle group are the continuous group
homomorphisms from the circle to itself. This file proves that each of them is `w ↦ w ^ n` for an
integer `n`. Mathlib's `Circle` is the unit circle in the complex numbers.

This is used to classify the helicity representations of a massless particle's little group,
where the rotations about the direction of motion form a circle group.

The proof lifts the homomorphism through the covering map `Circle.exp : ℝ → Circle`. The lift is
a continuous additive map `ℝ → ℝ`, hence multiplication by a real number. Since `Circle.exp` has
period `2 π`, this number is an integer.

## ii. Key results

- `Circle.exists_eq_zpow_of_continuous` : every continuous group homomorphism from the circle to
  itself is an integer power.

## iii. Table of contents

- A. Continuous homomorphisms of the circle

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

end Circle
