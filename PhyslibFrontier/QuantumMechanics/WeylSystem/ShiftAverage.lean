/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
/-!

# Averages over phase-space shifts

## i. Overview

Conjugation `a ↦ W(y) a W(-y)` with a Weyl operator shifts the observable `a` in phase space. It
multiplies the Weyl operator `W(x)` by the phase `e^{iω(x, y)}`. Averaging an observable with a
shifted copy of itself therefore suppresses `W(x)`, and removes it completely if the phase is `-1`.

For a symplectic form `ω`, i.e. an antisymmetric and nondegenerate one, such a shift exists for
every `x ≠ 0`. The identity `W(0) = 1` is unchanged by every average. In `NormLinearCombination`,
repeated averages are used to remove all Weyl operators except `1` from a superposition. This bounds
the coefficients of the superposition by its norm.

## ii. Key results

- `WeylSystem.shiftAverage` : the average `(a + W(y) a W(-y)) / 2` of an observable and its shift.
- `WeylSystem.shiftAverage_apply_eq_smul` : it multiplies `W(x)` by `(1 + e^{iω(x, y)}) / 2`.
- `WeylSystem.norm_shiftAverage_le` : averages over shifts do not increase the norm.
- `WeylSystem.exists_shiftAverage_apply_eq_zero` : for a symplectic form, every Weyl operator `W(x)`
  with `x ≠ 0` is removed by the average over some shift.

## iii. Table of contents

- A. The average over one shift

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3 (the Weyl relations), https://arxiv.org/pdf/math-ph/0511030#page=9.
  [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {𝒜 : Type*} [CStarAlgebra 𝒜] (W : WeylSystem ω 𝒜)

/-!

## A. The average over one shift

-/

/-- The average `(a + W(y) a W(-y)) / 2` of an observable `a` and its shift by the phase-space
vector `y`, as a linear map in `a`. For an antisymmetric form `ω` it multiplies the Weyl operator
`W(x)` by `(1 + e^{iω(x, y)}) / 2`. If this factor is zero, the average removes `W(x)`. For a
symplectic form, repeated averages remove all Weyl operators other than `1` from a superposition.
This is used to bound the coefficients of the superposition by its norm. -/
noncomputable def shiftAverage (y : V) : 𝒜 →ₗ[ℂ] 𝒜 :=
  (1 / 2 : ℂ) • (LinearMap.id + LinearMap.mulRight ℂ (W (-y)) ∘ₗ LinearMap.mulLeft ℂ (W y))

lemma shiftAverage_apply (y : V) (a : 𝒜) :
    W.shiftAverage y a = (1 / 2 : ℂ) • (a + W y * a * W (-y)) := rfl

/-- For an antisymmetric form `ω`, the average over a shift by the phase-space vector `y` multiplies
the Weyl operator `W(x)` by `(1 + e^{iω(x, y)}) / 2`. -/
lemma shiftAverage_apply_eq_smul (hω : ω.IsAlt) (x y : V) :
    W.shiftAverage y (W x) = ((1 / 2 : ℂ) * (1 + exp (I * ω x y))) • W x := by
  rw [shiftAverage_apply, W.apply_mul_apply_mul_apply_neg hω, mul_smul, add_smul, one_smul]

/-- For an antisymmetric form, averages over shifts leave the identity unchanged. -/
lemma shiftAverage_one (hω : ω.IsAlt) (y : V) : W.shiftAverage y 1 = 1 := by
  have h := W.shiftAverage_apply_eq_smul hω 0 y
  rw [W.apply_zero] at h
  rw [h]
  norm_num

/-- For an antisymmetric form, averages over shifts do not increase the norm, because a shift
preserves it. -/
lemma norm_shiftAverage_le (hω : ω.IsAlt) (y : V) (a : 𝒜) : ‖W.shiftAverage y a‖ ≤ ‖a‖ := by
  have hshift : ‖W y * a * W (-y)‖ = ‖a‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (W.mem_unitary hω _),
      CStarRing.norm_mem_unitary_mul _ (W.mem_unitary hω _)]
  rw [shiftAverage_apply, norm_smul]
  have := norm_add_le a (W y * a * W (-y))
  norm_num
  linarith

/-- For a symplectic form `ω`, every Weyl operator `W(x)` with `x ≠ 0` is removed by the average
over some shift. Any shift by a phase-space vector `y` with `ω(x, y) = π` does this. -/
lemma exists_shiftAverage_apply_eq_zero (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {x : V}
    (hx : x ≠ 0) : ∃ y, W.shiftAverage y (W x) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, ω x y ≠ 0 := by
    by_contra! h
    exact hx (hnd.1 x h)
  refine ⟨(Real.pi / ω x y) • y, ?_⟩
  rw [W.shiftAverage_apply_eq_smul hω, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy, mul_comm I,
    exp_pi_mul_I, add_neg_cancel, mul_zero, zero_smul]

end WeylSystem

end QuantumMechanics
