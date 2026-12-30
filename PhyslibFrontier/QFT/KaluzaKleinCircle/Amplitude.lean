/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.KaluzaKleinCircle.Mode

/-!
# Scalar field amplitudes on the Kaluza–Klein circle

## i. Overview

At a fixed spacetime point the Fourier amplitudes describe the field along
the compact dimension. For a real field the two opposite momenta carry
complex conjugate amplitudes.

## ii. Key results

- `KaluzaKleinCircle.amplitude_neg_of_real` : the reality condition on the modes.
- `KaluzaKleinCircle.hasSum_amplitude_mul_mode` : reconstruction of the field profile.
- `KaluzaKleinCircle.amplitude_eq_of_hasSum` : uniqueness of the amplitudes.

## iii. Table of contents

- A. Scalar field amplitudes on the Kaluza–Klein circle

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory

/-!
## A. Scalar field amplitudes on the Kaluza–Klein circle
-/

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-- The Fourier amplitude of a scalar field profile at a fixed spacetime point,
using the circle measure normalized to total volume one. -/
def amplitude (Φ : AddCircle K.period → ℂ) (n : ℤ) : ℂ := AddCircle.fourierCoeff Φ n

/-- Conjugating the scalar field reverses the momentum label of its conjugated amplitudes. -/
lemma amplitude_conj (Φ : AddCircle K.period → ℂ) (n : ℤ) :
    K.amplitude (fun y => conj (Φ y)) n = conj (K.amplitude Φ (-n)) := by
  simp only [amplitude, AddCircle.fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj,
    map_mul, AddCircle.fourier_neg]

/-- The opposite modes of a real scalar field have complex conjugate amplitudes. -/
lemma amplitude_neg_of_real (Φ : AddCircle K.period → ℝ) (n : ℤ) :
    K.amplitude (fun y => (Φ y : ℂ)) (-n) = conj (K.amplitude (fun y => (Φ y : ℂ)) n) := by
  simpa using K.amplitude_conj (fun y => (Φ y : ℂ)) (-n)

/-- The Fourier expansion reconstructs a continuous scalar profile with summable amplitudes. -/
lemma hasSum_amplitude_mul_mode (Φ : C(AddCircle K.period, ℂ))
    (h : Summable (K.amplitude Φ)) (y : ℝ) :
    HasSum (fun n => K.amplitude Φ n * K.mode n y) (Φ y) :=
  AddCircle.hasSum_fourier_series_apply_of_summable (f := Φ) h y

/-- In a convergent unordered expansion of the field, each coefficient is the
Fourier amplitude of the corresponding momentum mode. -/
lemma amplitude_eq_of_hasSum (Φ : AddCircle K.period → ℂ) (c : ℤ → ℂ)
    (h : ∀ y : ℝ, HasSum (fun n => c n * K.mode n y) (Φ y)) :
    K.amplitude Φ = c := by
  apply AddCircle.fourierCoeff_eq_of_hasSum
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa only [smul_eq_mul, mul_comm, mode] using h y

/-- A scalar profile on the circle with a convergent Fourier expansion vanishes
everywhere exactly when every Fourier
coefficient vanishes. -/
lemma eq_zero_iff_of_hasSum (Φ : AddCircle K.period → ℂ) (c : ℤ → ℂ)
    (h : ∀ y : ℝ, HasSum (fun n => c n * K.mode n y) (Φ y)) :
    Φ = 0 ↔ c = 0 := by
  constructor
  · rintro rfl
    rw [← K.amplitude_eq_of_hasSum _ _ h]
    funext n
    simp [amplitude, AddCircle.fourierCoeff]
  · rintro rfl
    funext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    simpa using (h y).tsum_eq.symm

end KaluzaKleinCircle
