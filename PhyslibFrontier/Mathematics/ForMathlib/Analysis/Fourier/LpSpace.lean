/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Fourier integrals of square-integrable functions

## i. Overview

For an absolutely integrable state the unitary Fourier transform agrees almost everywhere
with the Fourier integral. This allows pointwise estimates on the integral to be used in `L²`.

## ii. Key results

- `MeasureTheory.Lp.fourier_ae_eq` : compatibility of the two Fourier transforms.

## iii. Table of contents

- A. Comparison with the Fourier integral

## iv. References

* M. Reed, B. Simon, Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness,
  Section IX.1 (Schwartz functions and tempered distributions). [ref: Reed1975]

-/

@[expose] public section

namespace MeasureTheory.Lp

open scoped FourierTransform SchwartzMap ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-!

## A. Comparison with the Fourier integral

-/

/-- On absolutely integrable square-integrable functions the unitary Fourier transform agrees
almost everywhere with the Fourier integral. -/
lemma fourier_ae_eq {f : Lp (α := V) E 2} (hf : Integrable (⇑f) volume) :
    ⇑(𝓕 f : Lp (α := V) E 2) =ᵐ[volume] 𝓕 (⇑f) := by
  have hc : Continuous (𝓕 (⇑f)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have htest (g : 𝓢(V, ℂ)) : ∫ v, g v • (𝓕 f) v = ∫ v, g v • 𝓕 (⇑f) v := by
    rw [← toTemperedDistribution_apply, ← fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, toTemperedDistribution_apply, SchwartzMap.fourier_coe]
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner g.integrable hf
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable fun g hg hs => ?_
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using htest (hcomp.toSchwartzMap hd)

end MeasureTheory.Lp
