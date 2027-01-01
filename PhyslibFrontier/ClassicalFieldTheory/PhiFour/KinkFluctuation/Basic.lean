/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.FieldEquationResidual
/-!

# Small fluctuations about the φ⁴ kink

## i. Overview

The φ⁴ field equation is `∂²φ/∂t² - ∂²φ/∂x² + V'(φ) = 0`. Put `φ = kink + ε η` into its left-hand
side. The derivative with respect to `ε` at `ε = 0` is `∂²η/∂t² + H η`, where
`H = -d²/dx² + V''(kink)` is the fluctuation operator. In the coordinate `y = m (x - x₀) / 2`, with
`m` the mass of small oscillations about a vacuum, this operator is
`H = (m² / 4) (-d²/dy² + 4 - 6 / cosh² y)`.

Let `ψ` be a twice differentiable eigenfunction of `H` with eigenvalue `ω²`. Then the product
`ψ(x) cos(ω t + θ)` solves the linearized field equation, and it oscillates when `ω² > 0`. The
slope of the kink is an eigenfunction with eigenvalue zero. It is the translational mode, because
adding a small multiple of it to the kink moves the kink. It gives solutions that are constant or
grow linearly in time. To first order the growing ones describe a kink drifting at a constant
velocity.

The derivatives are Lean's `deriv`, which is zero where a function is not differentiable. So the
fluctuation operator has this meaning for twice differentiable functions.

## ii. Key results

- `ScalarField.PhiFour.kinkFluctuationOperator` : the fluctuation operator of the kink.
- `ScalarField.PhiFour.hasDerivAt_fieldEquationResidual_kink_add` : the linearization of the
  field equation about the kink.
- `ScalarField.PhiFour.kinkFluctuationOperator_comp` : the fluctuation operator in the
  coordinate `y`.
- `ScalarField.PhiFour.deriv_deriv_mul_cos_add_kinkFluctuationOperator` : the solution of the
  linearized field equation that an eigenfunction gives.
- `ScalarField.PhiFour.kinkFluctuationOperator_deriv_kink` : the translational mode.
- `ScalarField.PhiFour.deriv_deriv_mul_deriv_kink_add_kinkFluctuationOperator` : the drift of the
  kink.

## iii. Table of contents

- A. The fluctuation operator
- B. The fluctuation operator in terms of the mass
- C. Solutions from eigenfunctions
- D. The translational mode

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [appendix A.1](https://arxiv.org/pdf/2009.00355#page=17), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Real

variable (P : PhiFour) (x₀ : ℝ)

/-!

## A. The fluctuation operator

-/

/-- The operator `-d²/dx² + V''(kink)` governing small fluctuations about the φ⁴ kink centered at
`x₀`, where `V` is the potential
(cf. Lizunova and van Wezel, §A.1 [ref: lizunova_van_wezel_2020]). -/
def kinkFluctuationOperator (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv ψ) x + deriv (deriv P.potential) (P.kink x₀ x) * ψ x

/-- Linearizing the φ⁴ field equation about the φ⁴ kink gives `∂²η/∂t² + H η` for a perturbation
`η`, where `H` is the fluctuation operator acting on the spatial profile of `η` (cf. Lizunova and
van Wezel, §A.1 [ref: lizunova_van_wezel_2020]). -/
lemma hasDerivAt_fieldEquationResidual_kink_add {η : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : ContDiff ℝ 2 fun s => η s x) (hx : ContDiff ℝ 2 (η t)) :
    HasDerivAt (fun ε => P.fieldEquationResidual (fun s y => P.kink x₀ y + ε * η s y) t x)
      (deriv (deriv fun s => η s x) t + P.kinkFluctuationOperator x₀ (η t) x) 0 := by
  have hdd {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (ε x : ℝ) :
      deriv (deriv fun y => f y + ε * g y) x = deriv (deriv f) x + ε * deriv (deriv g) x := by
    have h1 : (deriv fun y => f y + ε * g y) = fun y => deriv f y + ε * deriv g y :=
      funext fun y => ((hf.differentiable two_ne_zero y).hasDerivAt.add
        ((hg.differentiable two_ne_zero y).hasDerivAt.const_mul ε)).deriv
    rw [h1]
    exact ((hf.differentiable_deriv_two x).hasDerivAt.add
      ((hg.differentiable_deriv_two x).hasDerivAt.const_mul ε)).deriv
  have hV : HasDerivAt (fun ε => deriv P.potential (P.kink x₀ x + ε * η t x))
      (deriv (deriv P.potential) (P.kink x₀ x) * η t x) 0 := by
    have h := P.hasDerivAt_deriv_potential (P.kink x₀ x + 0 * η t x)
    have hi : HasDerivAt (fun ε => P.kink x₀ x + ε * η t x) (η t x) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (η t x)).const_add (P.kink x₀ x)
    simpa [(P.hasDerivAt_deriv_potential _).deriv] using! h.comp 0 hi
  have hl (c : ℝ) : HasDerivAt (fun ε : ℝ => ε * c) c 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const c
  have hfun : (fun ε => P.fieldEquationResidual (fun s y => P.kink x₀ y + ε * η s y) t x) = fun ε =>
      ε * deriv (deriv fun s => η s x) t - (deriv (deriv (P.kink x₀)) x +
        ε * deriv (deriv (η t)) x) + deriv P.potential (P.kink x₀ x + ε * η t x) := by
    funext ε
    have h1 := hdd (f := fun _ => P.kink x₀ x) contDiff_const ht ε t
    have h2 := hdd (P.contDiff_kink x₀ (n := 2)) hx ε x
    rw [fieldEquationResidual, h2, h1]
    simp
  rw [hfun]
  convert ((hl _).sub ((hl (deriv (deriv (η t)) x)).const_add _)).add hV using 1
  rw [kinkFluctuationOperator]
  ring

/-!

## B. The fluctuation operator in terms of the mass

-/

lemma kinkFluctuationOperator_eq_tanh (ψ : ℝ → ℝ) (x : ℝ) : P.kinkFluctuationOperator x₀ ψ x =
    -deriv (deriv ψ) x +
      P.mass ^ 2 / 2 * (3 * tanh (P.mass / 2 * (x - x₀)) ^ 2 - 1) * ψ x := by
  rw [kinkFluctuationOperator, (P.hasDerivAt_deriv_potential _).deriv, P.kink_eq_mul_tanh_mass,
    P.mass_sq]
  ring

/-- In the coordinate `y = m (x - x₀) / 2` the fluctuation operator of the φ⁴ kink is
`(m² / 4) (-d²/dy² + 4 - 6 / cosh² y)`, where `m` is the mass of small oscillations about either
vacuum, `x₀` the center of the kink and `x` the position. -/
lemma kinkFluctuationOperator_comp (χ : ℝ → ℝ) (x : ℝ) :
    P.kinkFluctuationOperator x₀ (fun z => χ (P.mass / 2 * (z - x₀))) x =
      P.mass ^ 2 / 4 * (-deriv (deriv χ) (P.mass / 2 * (x - x₀)) +
        (4 - 6 / cosh (P.mass / 2 * (x - x₀)) ^ 2) * χ (P.mass / 2 * (x - x₀))) := by
  have hd (f : ℝ → ℝ) : (deriv fun z => f (P.mass / 2 * (z - x₀))) =
      fun z => P.mass / 2 * deriv f (P.mass / 2 * (z - x₀)) := by
    funext z
    rw [deriv_comp_sub_const (f := fun z => f (P.mass / 2 * z)), deriv_comp_mul_left, smul_eq_mul]
  rw [kinkFluctuationOperator_eq_tanh, hd, deriv_const_mul_field, hd,
    div_eq_mul_one_div 6, ← one_sub_tanh_sq]
  ring

/-!

## C. Solutions from eigenfunctions

-/

/-- If `ψ` is a twice differentiable eigenfunction of the fluctuation operator of the φ⁴ kink with
eigenvalue `ω²`, then `ψ(x) cos(ω t + θ)` solves the linearized field equation, where `x` is the
position, `t` the time and `θ` a phase. -/
lemma deriv_deriv_mul_cos_add_kinkFluctuationOperator {ψ : ℝ → ℝ} {ω : ℝ}
    (h : ∀ x, P.kinkFluctuationOperator x₀ ψ x = ω ^ 2 * ψ x) (θ t x : ℝ) :
    deriv (deriv fun s => ψ x * cos (ω * s + θ)) t +
      P.kinkFluctuationOperator x₀ (fun y => ψ y * cos (ω * t + θ)) x = 0 := by
  have hl (s : ℝ) : HasDerivAt (fun s => ω * s + θ) ω s := by
    simpa using ((hasDerivAt_id' s).const_mul ω).add_const θ
  have h1 : (deriv fun s => ψ x * cos (ω * s + θ)) = fun s => ψ x * (-sin (ω * s + θ) * ω) :=
    funext fun s => ((hl s).cos.const_mul _).deriv
  have h2 : (deriv fun y => ψ y * cos (ω * t + θ)) = fun y => deriv ψ y * cos (ω * t + θ) :=
    funext fun y => deriv_mul_const_field _
  have h3 := h x
  rw [kinkFluctuationOperator] at h3 ⊢
  rw [h1, (((hl t).sin.fun_neg.mul_const ω).const_mul (ψ x)).deriv, h2, deriv_mul_const_field]
  linear_combination cos (ω * t + θ) * h3

/-!

## D. The translational mode

-/

/-- The slope of the φ⁴ kink is a zero mode of the fluctuation operator
(cf. Lizunova and van Wezel, §A.1 [ref: lizunova_van_wezel_2020]). -/
lemma kinkFluctuationOperator_deriv_kink (x : ℝ) :
    P.kinkFluctuationOperator x₀ (deriv (P.kink x₀)) x = 0 := by
  have h1 : deriv (deriv (P.kink x₀)) = fun x => deriv P.potential (P.kink x₀ x) :=
    funext (P.deriv_deriv_kink x₀)
  have h2 := (P.hasDerivAt_deriv_potential (P.kink x₀ x)).comp x (P.hasDerivAt_kink x₀ x)
  rw [kinkFluctuationOperator, h1, (P.hasDerivAt_deriv_potential _).deriv, P.deriv_kink]
  rw [show deriv (fun x => deriv P.potential (P.kink x₀ x)) x = _ from h2.deriv]
  ring

/-- A multiple of the slope of the φ⁴ kink that depends linearly on time solves the linearized field
equation. -/
lemma deriv_deriv_mul_deriv_kink_add_kinkFluctuationOperator (a b t x : ℝ) :
    deriv (deriv fun s => (a + b * s) * deriv (P.kink x₀) x) t +
      P.kinkFluctuationOperator x₀ (fun y => (a + b * t) * deriv (P.kink x₀) y) x = 0 := by
  have h1 : (deriv fun s => (a + b * s) * deriv (P.kink x₀) x) =
      fun _ => b * deriv (P.kink x₀) x := funext fun s => by simp
  have h2 := P.kinkFluctuationOperator_deriv_kink x₀ x
  have h3 : (deriv fun y => (a + b * t) * deriv (P.kink x₀) y) =
      fun y => (a + b * t) * deriv (deriv (P.kink x₀)) y := funext fun y => deriv_const_mul_field _
  rw [kinkFluctuationOperator] at h2 ⊢
  rw [h1, deriv_const, h3, deriv_const_mul_field]
  linear_combination (a + b * t) * h2

end ScalarField.PhiFour
