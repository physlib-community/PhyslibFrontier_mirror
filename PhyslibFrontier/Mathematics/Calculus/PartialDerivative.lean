/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Const
/-!

# Partial derivatives of functions of several coordinates

## i. Overview

A point of a chart is a function `ι → ℝ` from a finite set of coordinate labels to the real
numbers. The partial derivative `∂_a f` of a function `f` on the chart is its derivative along the
coordinate direction `a`. It is the Fréchet derivative of `f` applied to the unit vector in the
direction `a`.

The partial derivative of a function that depends on a single coordinate `i` is the ordinary
derivative in the direction `i`, and zero in every other direction.

Partial derivatives obey the product rule. The partial derivative of a smooth function is smooth,
with one order of differentiability less.

## ii. Key results

- `partialDerivative` : the partial derivative of a function on the chart.
- `partialDerivative_of_hasDerivAt` : the partial derivatives of a function of one coordinate.
- `partialDerivative_of_eventuallyEq` : the same for a function that agrees with a function of
  one coordinate on a neighbourhood of the coordinate.
- `partialDerivative_mul` : the product rule.
- `partialDerivative_partialDerivative_mul` : the product rule for second partial derivatives.
- `ContDiffAt.partialDerivative` : the partial derivative of a smooth function is smooth.

## iii. Table of contents

- A. The partial derivative
- B. Functions of a single coordinate
- C. Sums and products

## iv. References

* None.

-/

@[expose] public section

/-!

## A. The partial derivative

-/

variable {ι : Type*} [DecidableEq ι]

/-- The partial derivative `∂_a f` of a function `f` on the chart `ι → ℝ` in the coordinate
direction `a`, at the point `p`. -/
noncomputable def partialDerivative (a : ι) (f : (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  fderiv ℝ f p (Pi.single a 1)

/-- The partial derivative of a constant function vanishes. -/
@[simp]
lemma partialDerivative_const (a : ι) (c : ℝ) (p : ι → ℝ) :
    partialDerivative a (fun _ => c) p = 0 := by
  simp [partialDerivative]

/-- The partial derivative of a function at a point depends only on its values near the point. -/
lemma partialDerivative_congr {f g : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (h : f =ᶠ[nhds p] g) (a : ι) : partialDerivative a f p = partialDerivative a g p := by
  simp only [partialDerivative, h.fderiv_eq]

/-!

## B. Functions of a single coordinate

-/

variable [Fintype ι]

/-- The partial derivative of a function `f` of the coordinate `i` alone is its derivative `f'` in
the direction `i` and zero in every other direction. -/
lemma partialDerivative_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {i : ι}
    {p : ι → ℝ} (hf : HasDerivAt f f' (p i)) (a : ι) :
    partialDerivative a (fun q => f (q i)) p = if a = i then f' else 0 := by
  have h := (hf.comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℝ) i p)).fderiv
  simp only [partialDerivative]
  rw [show (fun q : ι → ℝ => f (q i)) = f ∘ fun q => q i from rfl, h]
  by_cases ha : a = i
  · simp [ha]
  · simp [ha, Ne.symm ha]

/-- The partial derivative of a function that equals a function `g` of the coordinate `i` alone
near the point is the derivative `g'` of `g` in the direction `i` and zero in every other
direction. -/
lemma partialDerivative_of_eventuallyEq {f : (ι → ℝ) → ℝ} {g : ℝ → ℝ} {g' : ℝ} {i : ι}
    {p : ι → ℝ} {s : Set ℝ} (hs : s ∈ nhds (p i)) (hf : ∀ q : ι → ℝ, q i ∈ s → f q = g (q i))
    (hg : HasDerivAt g g' (p i)) (a : ι) :
    partialDerivative a f p = if a = i then g' else 0 := by
  rw [← partialDerivative_of_hasDerivAt hg a]
  refine partialDerivative_congr ?_ a
  have : ∀ᶠ q : ι → ℝ in nhds p, q i ∈ s := (continuous_apply i).continuousAt.eventually hs
  filter_upwards [this] with q hq using hf q hq

/-!

## C. Sums and products

-/

omit [Fintype ι] in
/-- The partial derivative of a sum of two functions is the sum of their partial derivatives. -/
lemma partialDerivative_add {f g : (ι → ℝ) → ℝ} {p : ι → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (a : ι) :
    partialDerivative a (fun q => f q + g q) p =
      partialDerivative a f p + partialDerivative a g p := by
  simp [partialDerivative, fderiv_fun_add hf hg]

/-- The product rule for the partial derivative of a product of two functions. -/
lemma partialDerivative_mul {f g : (ι → ℝ) → ℝ} {p : ι → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (a : ι) :
    partialDerivative a (fun q => f q * g q) p =
      partialDerivative a f p * g p + f p * partialDerivative a g p := by
  simp only [partialDerivative, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The partial derivative of a function that is `n` times continuously differentiable at a point
is `m` times continuously differentiable there, for `m + 1 ≤ n`. -/
lemma ContDiffAt.partialDerivative {f : (ι → ℝ) → ℝ} {p : ι → ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n) (a : ι) :
    ContDiffAt ℝ m (partialDerivative a f) p :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- The product rule for the second partial derivatives of a product of two functions that are
twice continuously differentiable at the point. -/
lemma partialDerivative_partialDerivative_mul {f g : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (a b : ι) :
    partialDerivative a (partialDerivative b (fun q => f q * g q)) p =
      partialDerivative a (partialDerivative b f) p * g p +
        partialDerivative b f p * partialDerivative a g p +
        (partialDerivative a f p * partialDerivative b g p +
          f p * partialDerivative a (partialDerivative b g) p) := by
  have hf1 : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g p := hg.differentiableAt (by norm_num)
  have hfb : DifferentiableAt ℝ (partialDerivative b f) p :=
    (hf.partialDerivative (m := 1) (by norm_num) b).differentiableAt (by norm_num)
  have hgb : DifferentiableAt ℝ (partialDerivative b g) p :=
    (hg.partialDerivative (m := 1) (by norm_num) b).differentiableAt (by norm_num)
  have h : partialDerivative b (fun q => f q * g q) =ᶠ[nhds p]
      fun q => partialDerivative b f q * g q + f q * partialDerivative b g q := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q hfq hgq
    exact partialDerivative_mul (hfq.differentiableAt (by norm_num))
      (hgq.differentiableAt (by norm_num)) b
  rw [partialDerivative_congr h, partialDerivative_add (hfb.fun_mul hg1) (hf1.fun_mul hgb),
    partialDerivative_mul hfb hg1, partialDerivative_mul hf1 hgb]
