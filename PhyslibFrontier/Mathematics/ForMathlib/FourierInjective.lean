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

The real part of the Fourier transform of a complex function `f` is half the Fourier transform of
the function `v ↦ f v + conj (f (-v))`. So if the real part vanishes everywhere, this function is
zero almost everywhere. Real fields, such as the electromagnetic potential, are real parts of
Fourier transforms, so their values only fix this function.

## ii. Key results

- `MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero` : an integrable function with zero
  Fourier transform is zero almost everywhere.
- `Real.fourier_conj_comp_neg` : the Fourier transform of `v ↦ conj (f (-v))` is the
  complex conjugate of the Fourier transform of `f`.
- `MeasureTheory.Integrable.ae_add_conj_comp_neg_eq_zero_of_re_fourier_eq_zero` : if the
  Fourier transform of an integrable function has zero real part, then
  `f v + conj (f (-v)) = 0` almost everywhere.

## iii. Table of contents

- A. Injectivity of the Fourier transform
- B. Functions with purely imaginary Fourier transform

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

/-!

## B. Functions with purely imaginary Fourier transform

-/

/-- For a complex function `f` on the finite-dimensional real inner product space `V`, the Fourier
transform of `v ↦ conj (f (-v))` is the complex conjugate of the Fourier transform of `f`. -/
lemma _root_.Real.fourier_conj_comp_neg (f : V → ℂ) (w : V) :
    𝓕 (fun v => starRingEnd ℂ (f (-v))) w = starRingEnd ℂ (𝓕 f w) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj,
    ← integral_neg_eq_self (fun v => Complex.exp (↑(-2 * Real.pi * inner ℝ v w) *
      Complex.I) • starRingEnd ℂ (f (-v)))]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp [inner_neg_left, ← Complex.exp_conj, map_ofNat]

/-- An integrable complex function `f` whose Fourier transform has zero real part everywhere
satisfies `f v + conj (f (-v)) = 0` for almost every `v`. -/
lemma Integrable.ae_add_conj_comp_neg_eq_zero_of_re_fourier_eq_zero {f : V → ℂ}
    (hf : Integrable f) (h : ∀ w, (𝓕 f w).re = 0) :
    ∀ᵐ v, f v + starRingEnd ℂ (f (-v)) = 0 := by
  have hf' : Integrable fun v => starRingEnd ℂ (f (-v)) :=
    hf.comp_neg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hf.comp_neg.aestronglyMeasurable) (ae_of_all _ fun v => by simp)
  have hadd : 𝓕 (f + fun v => starRingEnd ℂ (f (-v))) =
      𝓕 f + 𝓕 (fun v => starRingEnd ℂ (f (-v))) :=
    VectorFourier.fourierIntegral_add (L := innerₗ V) Real.continuous_fourierChar
      continuous_inner hf hf'
  refine (hf.add hf').ae_eq_zero_of_fourier_eq_zero fun w => ?_
  rw [congrFun hadd w, Pi.add_apply, Real.fourier_conj_comp_neg, Complex.add_conj, h w]
  simp

end MeasureTheory
