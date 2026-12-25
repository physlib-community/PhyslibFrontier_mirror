/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# Hadamard's lemma

## i. Overview

Let `f(x, t)` be a smooth function of a vector `x` and a real number `t`. Hadamard's lemma says that
the difference quotient `(f(x, t) - f(x, 0)) / t` extends to a smooth function of `(x, t)`, also at
`t = 0`. The extension is the integral `∫₀¹ ∂ₜf(x, a t) da`.

## ii. Key results

- `ContDiff.exists_contDiff_smul_eq_sub` : Hadamard's lemma with a parameter.

## iii. Table of contents

- A. Hadamard's lemma

## iv. References

* Wikipedia contributors, Hadamard's lemma, section Proof.
  <https://en.wikipedia.org/wiki/Hadamard%27s_lemma#Proof>. [ref: wikipedia_hadamards_lemma]

-/

@[expose] public section

/-!

## A. Hadamard's lemma

-/

/-- **Hadamard's lemma** with a parameter says that for a smooth function `f` on `E × ℝ` there is a
smooth function `q` with `t • q (x, t) = f (x, t) - f (x, 0)`. -/
lemma ContDiff.exists_contDiff_smul_eq_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E × ℝ → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ q : E × ℝ → F, ContDiff ℝ (⊤ : ℕ∞) q ∧ ∀ x t, t • q (x, t) = f (x, t) - f (x, 0) := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (E × ℝ) × ℝ => fderiv ℝ f (p.1.1, p.2 * p.1.2) (0, 1) :=
    ((hf.fderiv_right (by simp)).comp (by fun_prop)).clm_apply contDiff_const
  refine ⟨fun p => ∫ a in (0 : ℝ)..1, fderiv ℝ f (p.1, a * p.2) (0, 1),
    hf'.parametric_intervalIntegral, fun x t => ?_⟩
  have hd (a : ℝ) :
      HasDerivAt (fun a : ℝ => f (x, a * t)) (t • fderiv ℝ f (x, a * t) (0, 1)) a := by
    have hline : HasDerivAt (fun a : ℝ => (x, a * t)) ((0 : E), t) a :=
      (hasDerivAt_const a x).prodMk (by simpa using (hasDerivAt_id a).mul_const t)
    have := (hf.differentiable (by simp) (x, a * t)).hasFDerivAt.comp_hasDerivAt a hline
    rwa [show ((0 : E), t) = t • ((0 : E), (1 : ℝ)) by simp, map_smul] at this
  have hcont : Continuous fun a : ℝ => t • fderiv ℝ f (x, a * t) (0, 1) :=
    (hf'.continuous.comp (f := fun a : ℝ => ((x, t), a)) (by fun_prop)).const_smul t
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hd a) (hcont.intervalIntegrable _ _)]
  simp
