/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.CombinedDenominator.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarBubble.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.DimensionalMasterIntegral
/-!

# Effective squared mass of the scalar bubble

## i. Overview

The two internal lines carry momenta `ℓ + p` and `ℓ`. The Feynman parameter `x`
weights the first denominator. Shifting the loop momentum by `x • p` leaves an
effective squared mass depending only on the external momentum squared and `x`.

## ii. Key results

- `combinedDenominator_eq` completes the square.

## iii. Table of contents

- A. Effective squared mass

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5, integral representations.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FeynmanParametrisation.ScalarBubble

variable (B : ScalarBubble) {d : ℕ} {s x : ℝ}

/-!

## A. Effective squared mass

-/

/-- Effective squared mass of the scalar bubble after shifting loop momentum `ℓ` to
`ℓ + x • p` for Feynman parameter `x` and external momentum `p` of squared norm `s`. -/
def effectiveMassSquared (s x : ℝ) : ℝ :=
  combinedDenominator B.firstMassSquared B.secondMassSquared x + x * (1 - x) * s

lemma continuous_effectiveMassSquared (s : ℝ) : Continuous (B.effectiveMassSquared s) := by
  have hc : Continuous (combinedDenominator B.firstMassSquared B.secondMassSquared) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_combinedDenominator _ _ x).continuousAt
  exact hc.add (by fun_prop)

/-- The effective squared mass of a massive Euclidean bubble stays positive throughout
the Feynman parameter interval. -/
lemma effectiveMassSquared_pos (hs : 0 ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < B.effectiveMassSquared s x :=
  add_pos_of_pos_of_nonneg
    (combinedDenominator_pos B.firstMassSquared_pos B.secondMassSquared_pos hx)
    (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hs)

/-- The combined bubble denominator is the effective squared mass plus the square of
the loop momentum shifted by the Feynman parameter times the external momentum. -/
lemma combinedDenominator_eq (p ℓ : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    combinedDenominator (‖ℓ + p‖ ^ 2 + B.firstMassSquared) (‖ℓ‖ ^ 2 + B.secondMassSquared) x =
      ‖ℓ + x • p‖ ^ 2 + B.effectiveMassSquared (‖p‖ ^ 2) x := by
  rw [effectiveMassSquared, combinedDenominator, combinedDenominator, norm_add_sq_real,
    norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma continuousOn_dimensionalMasterIntegral (D : ℝ) (hs : 0 ≤ s) :
    ContinuousOn (fun x => dimensionalMasterIntegral D 2 (B.effectiveMassSquared s x))
      (Icc (0 : ℝ) 1) := by
  simp_rw [dimensionalMasterIntegral_eq]
  exact continuousOn_const.mul ((B.continuous_effectiveMassSquared s).continuousOn.rpow
    continuousOn_const fun _ hx => Or.inl (B.effectiveMassSquared_pos hs hx).ne')

lemma continuous_integral_effectiveMassSquared_rpow (hs : 0 ≤ s) :
    Continuous (fun ε : ℝ => ∫ x in (0 : ℝ)..1, B.effectiveMassSquared s x ^ (-ε)) := by
  let c := projIcc (0 : ℝ) 1 zero_le_one
  let f := fun ε x : ℝ => B.effectiveMassSquared s (c x) ^ (-ε)
  have hc : Continuous c := continuous_projIcc
  have hf : Continuous (Function.uncurry f) := by
    exact ((B.continuous_effectiveMassSquared s).comp
      (continuous_subtypeVal.comp (hc.comp continuous_snd))).rpow continuous_fst.neg
        fun z => Or.inl (B.effectiveMassSquared_pos hs (c z.2).property).ne'
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1).congr fun ε => intervalIntegral.integral_congr ?_
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [f, c, projIcc_of_mem zero_le_one hx]

end FeynmanParametrisation.ScalarBubble
