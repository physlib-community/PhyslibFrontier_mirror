/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.KaluzaKleinCircle.RegularExpansion

/-!
# Fourier expansion of the five-dimensional wave residual

## i. Overview

The wave residual measures the departure of a scalar field from a massless solution
on Minkowski spacetime times a circle. We use natural units and mostly positive signature.

## ii. Key results

- `KaluzaKleinCircle.RegularExpansion.hasSum_waveResidual` : each Fourier amplitude
  of the wave residual is a four-dimensional Klein–Gordon residual.

## iii. Table of contents

- A. Wave residual on the cylinder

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
## A. Wave residual on the cylinder
-/

/-- Left side of the five-dimensional massless wave equation with the compact
circle lifted to the real line. -/
def waveResidual (Φ : SpaceTime 3 → AddCircle K.period → ℂ) (x : SpaceTime 3) (y : ℝ) : ℂ :=
  waveOperator (fun z => Φ z y) x + deriv (deriv (fun t : ℝ => Φ x t)) y

/-- The Fourier coefficients along the compact circle of the five-dimensional massless
scalar wave residual are the four-dimensional Klein–Gordon residuals. -/
lemma RegularExpansion.hasSum_waveResidual {K : KaluzaKleinCircle}
    {Φ : SpaceTime 3 → AddCircle K.period → ℂ} {φ : ℤ → SpaceTime 3 → ℂ}
    (h : K.RegularExpansion Φ φ)
    (x : SpaceTime 3) (y : ℝ) :
    HasSum (fun n => (waveOperator (φ n) x - (K.mass n : ℂ) ^ 2 * φ n x) * K.mode n y)
      (K.waveResidual Φ x y) := by
  simpa only [waveResidual, add_mul, neg_mul, sub_eq_add_neg] using
    (h.hasSum_waveOperator x y).add (h.hasSum_deriv_deriv x y)

end KaluzaKleinCircle
