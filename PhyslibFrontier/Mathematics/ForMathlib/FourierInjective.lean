/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
/-!

# Injectivity of the Fourier transform on integrable functions

## i. Overview

The Fourier transform resolves a function of position into its wavevector components. These
components should fix the function, and this file proves that they do for integrable functions. The
result is used to show that the Schrödinger representation of quantum mechanics is irreducible.

The Fourier inversion formula recovers an integrable function from its Fourier transform when that
transform is itself integrable. Uniqueness needs no such condition: an integrable function whose
Fourier transform vanishes everywhere is zero almost everywhere. We prove this on a
finite-dimensional real inner product space.

The proof moves the Fourier transform onto a Schwartz function, a smooth function that decays
rapidly together with all its derivatives. If `𝓕 f = 0`, then `∫ 𝓕 g • f = ∫ g • 𝓕 f = 0` for every
Schwartz function `g`. Every Schwartz function is the Fourier transform of another one, so the
integral of `f` against every smooth function of compact support vanishes.

## ii. Key results

- `MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero` : an integrable function with zero
  Fourier transform is zero almost everywhere.

## iii. Table of contents

- A. Injectivity of the Fourier transform

## iv. References

* Wikipedia contributors, Fourier transform, section Definition, subsection Lebesgue integrable
  functions. It states that the Fourier transform is one-to-one on integrable functions. It
  states this for functions on the real line.
  <https://en.wikipedia.org/wiki/Fourier_transform#Lebesgue_integrable_functions>.
  [ref: wikipedia_fourier_transform]
* Wikipedia contributors, Fourier transform, section Fourier transform on function spaces,
  subsection Tempered distributions, the multiplication formula. It moves the Fourier transform
  from one function onto the other under the integral, which is the step `∫ 𝓕 g • f = ∫ g • 𝓕 f`
  of the proof here.
  <https://en.wikipedia.org/wiki/Fourier_transform#Tempered_distributions>.
  [ref: wikipedia_fourier_transform]
* M. Reed, B. Simon, Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness,
  Section IX.1 (the Fourier transform on Schwartz functions and on tempered distributions).
  [ref: Reed1975]

-/

@[expose] public section

namespace MeasureTheory

open scoped FourierTransform SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-!

## A. Injectivity of the Fourier transform

-/

/-- An integrable function whose Fourier transform vanishes everywhere is zero almost
everywhere. This is the uniqueness theorem for the Fourier transform (Wikipedia, Fourier
transform, section Definition). -/
lemma Integrable.ae_eq_zero_of_fourier_eq_zero {f : V → E} (hf : Integrable f)
    (h : ∀ w, 𝓕 f w = 0) : f =ᵐ[volume] 0 := by
  have hschwartz (g : 𝓢(V, ℂ)) : ∫ v, g v • f v = 0 := by
    have hflip : ∫ v, 𝓕 (⇑(𝓕⁻ g : 𝓢(V, ℂ))) v • f v = ∫ w, (𝓕⁻ g : 𝓢(V, ℂ)) w • 𝓕 f w := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
        Real.continuous_fourierChar continuous_inner (𝓕⁻ g : 𝓢(V, ℂ)).integrable hf
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] at hflip
    simpa [h] using hflip
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hsupp => ?_
  have hcomp : HasCompactSupport fun v => (g v : ℂ) := hsupp.comp_left Complex.ofReal_zero
  exact (integral_congr_ae (.of_forall fun v => (Complex.coe_smul (g v) (f v)).symm)).trans
    (hschwartz (hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)))

end MeasureTheory
