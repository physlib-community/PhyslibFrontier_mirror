/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import PhyslibFrontier.QFT.TwoToTwoKinematics.FixedTransferScattering
/-!

# Continuous rapidity at fixed transfer

## i. Overview

For positive masses, distances to the two physical endpoints in the s plane give
an inverse to the elastic s parametrization even where its derivative vanishes.
The maximum in the formula keeps the argument of the real inverse hyperbolic
cosine in its domain.

## ii. Key results

- `TwoToTwoKinematics.fixedTransferRapidityExtension_mandelstam` recovers rapidity
  throughout the closed right half-strip.

## iii. Table of contents

- A. Reconstruction from endpoint distances

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

noncomputable section

open Lorentz Set
open scoped Real

/-!

## A. Reconstruction from endpoint distances

-/

variable (c : SpeedOfLight) (m n q : ℝ)

/-- Continuous extension of the upper half-plane rapidity for positive masses `m` and `n`
at light speed `c` and transverse momentum `q * c.val`. The sum and difference of the
s-plane distances to the values at rapidities zero and iπ determine the real and
imaginary parts.
Below the real axis the formula reflects the input into the upper half-plane. -/
def fixedTransferRapidityExtension (s : ℂ) : ℂ :=
  let a := ‖s - (fixedTransferScattering c m n q 0).mandelstam 0 1‖
  let b := ‖s - (fixedTransferScattering c m n q (π * Complex.I)).mandelstam 0 1‖
  let d := 2 * (2 * (transverseMass m q * c.val) * (transverseMass n q * c.val))
  ↑(Real.arcosh (max 1 ((b + a) / d))) + ↑(Real.arccos ((b - a) / d)) * Complex.I

lemma fixedTransferRapidityExtension_eq (s : ℂ) :
    fixedTransferRapidityExtension c m n q s =
      let a := ‖s - (fixedTransferScattering c m n q 0).mandelstam 0 1‖
      let b := ‖s - (fixedTransferScattering c m n q (π * Complex.I)).mandelstam 0 1‖
      let d := 2 * (2 * (transverseMass m q * c.val) * (transverseMass n q * c.val))
      ↑(Real.arcosh (max 1 ((b + a) / d))) + ↑(Real.arccos ((b - a) / d)) * Complex.I := rfl

variable {m n}

/-- The extension of the fixed-transfer rapidity is continuous even at the s-plane
values for rapidities zero and iπ. -/
lemma continuous_fixedTransferRapidityExtension :
    Continuous (fixedTransferRapidityExtension c m n q) := by
  rw [show fixedTransferRapidityExtension c m n q = _ from
    funext (fixedTransferRapidityExtension_eq c m n q)]
  refine Continuous.add (Complex.continuous_ofReal.comp
    (Real.continuousOn_arcosh.comp_continuous ?_ ?_)) ?_
  · fun_prop
  · exact fun _ => le_max_left _ _
  · fun_prop

variable (hm : 0 < m) (hn : 0 < n) {z : ℂ}

include hm hn in
/-- For positive masses the s invariant determines the fixed-transfer rapidity
throughout the closed right half-strip between imaginary parts zero and π. -/
lemma fixedTransferRapidityExtension_mandelstam (hz : 0 ≤ z.re) (hi : z.im ∈ Icc 0 π) :
    fixedTransferRapidityExtension c m n q
      ((fixedTransferScattering c m n q z).mandelstam 0 1) = z := by
  let k := 2 * (transverseMass m q * c.val) * (transverseMass n q * c.val)
  have hk : 0 < k := two_mul_transverseMass_mul_transverseMass_pos c q hm hn
  have ha (x y : ℝ) : (k * (x + y) + k * (x - y)) / (2 * k) = x := by
    field_simp
    ring
  have hb (x y : ℝ) : (k * (x + y) - k * (x - y)) / (2 * k) = y := by
    field_simp
    ring
  simp only [fixedTransferRapidityExtension_eq,
    norm_mandelstam_fixedTransferScattering_sub_mandelstam_fixedTransferScattering_zero c q hm hn,
    norm_mandelstam_fixedTransferScattering_sub_mandelstam_fixedTransferScattering_pi_mul_I
      c q hm hn]
  rw [ha, hb, max_eq_right (Real.one_le_cosh _), Real.arcosh_cosh hz,
    Real.arccos_cos hi.1 hi.2, Complex.re_add_im]


end

end TwoToTwoKinematics
