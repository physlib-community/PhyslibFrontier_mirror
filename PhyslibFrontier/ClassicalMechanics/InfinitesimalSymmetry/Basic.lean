/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
/-!

# Infinitesimal symmetries of a potential

## i. Overview

Let `V` be a potential on a real vector space `E` of configurations `φ`. A linear symmetry
transformation close to the identity moves a configuration by `φ ↦ φ + ε T φ`, where `ε` is small
and the linear map `T` is the generator of the transformation. The potential is invariant under
it to first order in `ε` when its derivative along `T φ` vanishes at every configuration,
`∂V(φ)(T φ) = 0`. Then `T` is an infinitesimal symmetry of `V`.

Differentiating `∂V(φ)(T φ) = 0` once more, in a direction `ψ`, relates the second derivatives of
the potential to its first derivatives, `∂²V(φ₀)(ψ, T φ₀) + ∂V(φ₀)(T ψ) = 0`. At an equilibrium
the first derivatives vanish, and this identity becomes Goldstone's theorem.

## ii. Key results

- `ClassicalMechanics.IsInfinitesimalSymmetry` : the generator `T` is an infinitesimal symmetry
  of the potential.
- `ClassicalMechanics.IsInfinitesimalSymmetry.fderiv_fderiv_apply_add_fderiv_apply_eq_zero` :
  the identity `∂²V(φ₀)(ψ, T φ₀) + ∂V(φ₀)(T ψ) = 0`.

## iii. Table of contents

- A. Infinitesimal symmetries
- B. The second derivatives of the potential

## iv. References

* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (a symmetry of the potential written as `φ ↦ φ + α Δ(φ)` with `Δ` linear, and its second
  derivative at the minimum). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!

## A. Infinitesimal symmetries

-/

/-- The linear map `T` generates an infinitesimal symmetry of the potential `V` when `V` is
unchanged to first order under `φ ↦ φ + ε T φ`, that is `∂V(φ)(T φ) = 0` at every
configuration `φ`. -/
def IsInfinitesimalSymmetry (V : E → ℝ) (T : E →L[ℝ] E) : Prop :=
  ∀ φ, fderiv ℝ V φ (T φ) = 0

namespace IsInfinitesimalSymmetry

variable {V : E → ℝ} {T : E →L[ℝ] E}

/-!

## B. The second derivatives of the potential

-/

/-- For an infinitesimal symmetry `T` of the potential, the second derivative of `V` at `φ₀`
along a displacement `ψ` and the symmetry direction `T φ₀` cancels the first derivative along
`T ψ`, `∂²V(φ₀)(ψ, T φ₀) + ∂V(φ₀)(T ψ) = 0`. -/
lemma fderiv_fderiv_apply_add_fderiv_apply_eq_zero (hT : IsInfinitesimalSymmetry V T) {φ₀ : E}
    (hV : DifferentiableAt ℝ (fderiv ℝ V) φ₀) (ψ : E) :
    fderiv ℝ (fderiv ℝ V) φ₀ ψ (T φ₀) + fderiv ℝ V φ₀ (T ψ) = 0 := by
  have h := HasFDerivAt.clm_apply hV.hasFDerivAt T.hasFDerivAt
  have h0 : (fun φ => fderiv ℝ V φ (T φ)) = fun _ => (0 : ℝ) := funext hT
  rw [h0] at h
  have := congrArg (fun L => L ψ) (h.unique (hasFDerivAt_const 0 φ₀))
  simpa [add_comm] using this

end IsInfinitesimalSymmetry

end ClassicalMechanics
