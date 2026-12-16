/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.BilinearForm.Properties
/-!

# Twisted translation operators on phase space

## i. Overview

Let `V` be a phase space with a bilinear form `ω`, for example the symplectic form. We consider
states that assign a complex amplitude `ψ(y)` to each phase-space vector `y`, with
`∑_y |ψ(y)|² < ∞`. For each phase-space vector `x`, this file defines an operator on these states.
It translates the amplitudes by `x` and multiplies them by a phase,
`(W(x) ψ)(y) = e^{iω(x, y)/2} ψ(y + x)`.

The phase is the twist in the name. Without it, all these operators would commute. With it, and for
an antisymmetric form, they satisfy the Weyl relations `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`. This
is shown in `WeylSystem.twistedRegularRepresentation`.

## ii. Key results

- `twistedTranslationOperator` : the operators `(W(x) ψ)(y) = e^{iω(x, y)/2} ψ(y + x)`.
- `norm_twistedTranslationOperator_apply` : they preserve the norm of every state.

## iii. Table of contents

- A. The twisted translation operators

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3 (the Weyl relations), https://arxiv.org/pdf/math-ph/0511030#page=9.
  [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

open Complex
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)

/-!

## A. The twisted translation operators

-/

/-- For a bilinear form `ω` on phase space and a phase-space vector `x`, the operator
`(W(x) ψ)(y) = e^{iω(x, y)/2} ψ(y + x)`. It acts on square-summable families `ψ` of amplitudes
`ψ(y)`, one for each phase-space vector `y`. It translates the amplitudes by `x` and multiplies them
by a phase. Neither step changes `∑_y |ψ(y)|²`, so the operator is bounded.

If `ω` is antisymmetric, these operators satisfy the Weyl relations. This works for every phase
space, including infinite-dimensional ones. The operators are therefore used to construct the Weyl
algebra, `WeylAlgebra`.

This is not the translation operator of wavefunctions in position space. That operator has no phase
and shifts only the position. -/
def twistedTranslationOperator (x : V) :
    lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2 :=
  have hmem (ψ : lp (fun _ : V => ℂ) 2) :
      Memℓp (fun y => exp (I * ω x y / 2) * ψ (y + x)) 2 := by
    refine (memℓp_gen_iff (by simp)).2 ?_
    simpa [norm_exp, Function.comp_def] using
      ((memℓp_gen_iff (by simp)).1 (lp.memℓp ψ)).comp_injective (add_left_injective x)
  LinearIsometry.toContinuousLinearMap
    { toFun ψ := ⟨fun y => exp (I * ω x y / 2) * ψ (y + x), hmem ψ⟩
      map_add' ψ φ := by ext y; exact mul_add _ _ _
      map_smul' c ψ := by ext y; simp [mul_left_comm]
      norm_map' ψ := by
        rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp),
          ← (Equiv.addRight x).tsum_eq fun y => ‖ψ y‖ ^ (2 : ℝ≥0∞).toReal]
        simp [norm_exp] }

lemma twistedTranslationOperator_apply (x : V) (ψ : lp (fun _ : V => ℂ) 2) (y : V) :
    twistedTranslationOperator ω x ψ y = exp (I * ω x y / 2) * ψ (y + x) := rfl

/-- The twisted translation operators preserve the norm of every state. -/
@[simp]
lemma norm_twistedTranslationOperator_apply (x : V) (ψ : lp (fun _ : V => ℂ) 2) :
    ‖twistedTranslationOperator ω x ψ‖ = ‖ψ‖ := by
  rw [twistedTranslationOperator, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

end QuantumMechanics
