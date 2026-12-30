/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.KaluzaKleinCircle.WaveResidual

/-!
# Wave equation on Minkowski spacetime times a circle

## i. Overview

We use natural units and the mostly positive signature. The compact derivative acts
on the lift to the real line. The other four derivatives act along inertial coordinate
lines. For a convergent Fourier expansion we require summable bounds on the first
and second derivatives along each line. These bounds can vary from line to line.
The compact momentum then supplies the mass term in each mode equation.

## ii. Key results

- `KaluzaKleinCircle.waveEquation_iff` : equivalence of the massless wave equation
  and the tower of four-dimensional Klein–Gordon equations.

## iii. Table of contents

- A. Wave equation on the cylinder
- B. Reduction to the Klein–Gordon equations

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open SpaceTime (waveOperator)

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-!
## A. Wave equation on the cylinder
-/

/-- The massless scalar wave equation on spacetime times the compact circle. -/
def WaveEquation (Φ : SpaceTime 3 → AddCircle K.period → ℂ) : Prop :=
  ∀ x y, K.waveResidual Φ x y = 0

variable {K} {Φ : SpaceTime 3 → AddCircle K.period → ℂ} {φ : ℤ → SpaceTime 3 → ℂ}

/-!
## B. Reduction to the Klein–Gordon equations
-/

/-- A scalar field with a regular Fourier expansion along the compact circle obeys
the five-dimensional massless wave equation
exactly when every mode obeys its four-dimensional Klein–Gordon equation. -/
lemma waveEquation_iff (h : K.RegularExpansion Φ φ) :
    K.WaveEquation Φ ↔ ∀ n x, waveOperator (φ n) x - (K.mass n : ℂ) ^ 2 * φ n x = 0 := by
  constructor
  · intro hw n x
    have hs := h.hasSum_waveResidual x
    simp_rw [hw x] at hs
    exact congrFun ((K.eq_zero_iff_of_hasSum 0 _ hs).mp rfl) n
  · intro hk x y
    have hs := h.hasSum_waveResidual x y
    simp_rw [fun n => hk n x, zero_mul] at hs
    exact hs.unique hasSum_zero

/-- The five-dimensional massless wave equation holds exactly when every Fourier mode
satisfies the four-dimensional Klein–Gordon equation with mass equal to the absolute
mode number divided by the compactification radius. -/
lemma waveEquation_iff_of_radius (h : K.RegularExpansion Φ φ) :
    K.WaveEquation Φ ↔ ∀ n x,
      waveOperator (φ n) x - (n : ℂ) ^ 2 / (K.radius : ℂ) ^ 2 * φ n x = 0 := by
  simp only [waveEquation_iff h, ← Complex.ofReal_pow, mass_eq, div_pow, sq_abs,
    Complex.ofReal_div]
  push_cast
  rfl

/-- The zero mode of a massless five-dimensional solution obeys the massless
four-dimensional wave equation. -/
lemma WaveEquation.waveOperator_zero (hw : K.WaveEquation Φ) (h : K.RegularExpansion Φ φ) :
    waveOperator (φ 0) = 0 := by
  funext x
  simpa using (waveEquation_iff h).mp hw 0 x

end KaluzaKleinCircle
