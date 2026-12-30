/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ChargeDefect
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-!

# Momentum permutations in two-particle scattering

## i. Overview

Linear momentum charges impose no further constraint. In contrast, conserving all components
of the additive tensor with one-particle value `p ⊗ p` would preclude any change of the
unordered pair of momenta. We test this tensor against two copies of a linear functional.

## ii. Key results

- `TwoToTwoKinematics.forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation` :
  quadratic charges detect permutations.

## iii. Table of contents

- A. Characterizing permutations by quadratic charges

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

namespace TwoToTwoKinematics

/-!

## A. Characterizing permutations by quadratic charges

-/

variable {V : Type*} [AddCommGroup V] (K : TwoToTwoKinematics V)

/-- The two outgoing momenta coincide with the incoming pair in either order. -/
def IsMomentumPermutation : Prop :=
  (-K.momentum 2 = K.momentum 0 ∧ -K.momentum 3 = K.momentum 1) ∨
  (-K.momentum 2 = K.momentum 1 ∧ -K.momentum 3 = K.momentum 0)

/-- Permuting the momenta conserves every species-independent additive charge. -/
lemma IsMomentumPermutation.chargeDefect_eq_zero {K : TwoToTwoKinematics V}
    (h : K.IsMomentumPermutation) (q : V → ℝ) : K.chargeDefect q = 0 := by
  rcases h with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ <;> simp [chargeDefect, h₂, h₃, add_comm]

variable [Module ℝ V]

/-- Conservation of all squared momentum projections is equivalent to mere permutation
of the momenta. -/
lemma forall_chargeDefect_squared_eq_zero_iff_isMomentumPermutation :
    (∀ f : V →ₗ[ℝ] ℝ, K.chargeDefect (fun p => f p ^ 2) = 0) ↔
      K.IsMomentumPermutation := by
  refine ⟨fun h => ?_, fun h _ => h.chargeDefect_eq_zero _⟩
  have hp (f : V →ₗ[ℝ] ℝ) :
      f (K.momentum 0 + K.momentum 2) * f (K.momentum 1 + K.momentum 2) = 0 := by
    exact (mul_eq_zero.mp ((K.chargeDefect_squared f).symm.trans (h f))).resolve_left (by norm_num)
  have hs := K.momentum_zero_add_momentum_one
  by_cases h₀ : K.momentum 0 + K.momentum 2 = 0
  · left
    constructor
    · linear_combination (norm := abel) -h₀
    · linear_combination (norm := abel) h₀ - hs
  by_cases h₁ : K.momentum 1 + K.momentum 2 = 0
  · right
    constructor
    · linear_combination (norm := abel) -h₁
    · linear_combination (norm := abel) h₁ - hs
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ h₀
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℝ h₁
  have he := hp (f + g)
  rw [LinearMap.add_apply, LinearMap.add_apply, (mul_eq_zero.mp (hp f)).resolve_left hf,
    (mul_eq_zero.mp (hp g)).resolve_right hg, add_zero, zero_add] at he
  exact (mul_ne_zero hf hg he).elim

end TwoToTwoKinematics
