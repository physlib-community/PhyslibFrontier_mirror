/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Calculus.SmoothSeries
public import PhyslibFrontier.QFT.KaluzaKleinCircle.Amplitude
public import PhyslibFrontier.QFT.KaluzaKleinCircle.Mass
public import PhyslibFrontier.SpaceAndTime.SpaceTime.WaveOperator

/-!
# Regular Fourier expansions on spacetime times a circle

## i. Overview

The compact derivative acts on the lift to the real line. The other four
derivatives act along inertial coordinate
lines. For a convergent Fourier expansion we require summable bounds on the first
and second derivatives along each line. These bounds can vary from line to line.

## ii. Key results

- `KaluzaKleinCircle.RegularExpansion.hasSum_deriv_deriv` : second compact derivative.
- `KaluzaKleinCircle.RegularExpansion.hasSum_waveOperator` : spacetime wave operator.

## iii. Table of contents

- A. Regularity of the Fourier expansion
- B. Differentiation along the circle
- C. Differentiation in spacetime

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open Complex (I)
open ComplexConjugate

open SpaceTime (coordinateProfile secondPartial waveOperator)

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-!
## A. Regularity of the Fourier expansion
-/

/-- A Fourier expansion with twice differentiable mode amplitudes along coordinate lines.
The derivative bounds are uniform along each line, not necessarily across spacetime. -/
structure RegularExpansion (Φ : SpaceTime 3 → AddCircle K.period → ℂ)
    (φ : ℤ → SpaceTime 3 → ℂ) : Prop where
  /-- The modes sum to the field on every circle. -/
  expansion : ∀ x (y : ℝ), HasSum (fun n => φ n x * K.mode n y) (Φ x y)
  /-- Fourier amplitudes are absolutely summable with weight equal to the magnitude
  of the compact momentum. -/
  firstMoment : ∀ x, Summable fun n => ‖φ n x‖ * K.mass n
  /-- Fourier amplitudes are absolutely summable with weight equal to the square
  of the compact momentum. -/
  secondMoment : ∀ x, Summable fun n => ‖φ n x‖ * K.mass n ^ 2
  /-- Each Fourier mode amplitude has first partial derivatives
  with respect to each spacetime coordinate. -/
  differentiable : ∀ x μ n, Differentiable ℝ (coordinateProfile (φ n) x μ)
  /-- Each Fourier mode amplitude has pure second partial derivatives
  with respect to each spacetime coordinate. -/
  differentiable_deriv : ∀ x μ n, Differentiable ℝ (deriv (coordinateProfile (φ n) x μ))
  /-- Summable majorants for the first and second derivatives of the Fourier mode amplitudes
  on each spacetime coordinate line. -/
  bounds : ∀ x μ, ∃ u : ℤ → ℝ, Summable u ∧ ∀ n t,
    ‖deriv (coordinateProfile (φ n) x μ) t‖ ≤ u n ∧
    ‖deriv (deriv (coordinateProfile (φ n) x μ)) t‖ ≤ u n

variable {K} {Φ : SpaceTime 3 → AddCircle K.period → ℂ} {φ : ℤ → SpaceTime 3 → ℂ}

/-- The coefficient fields in a regular expansion are the Fourier amplitudes. -/
lemma RegularExpansion.amplitude_eq (h : K.RegularExpansion Φ φ) (x : SpaceTime 3) (n : ℤ) :
    K.amplitude (Φ x) n = φ n x :=
  congrFun (K.amplitude_eq_of_hasSum _ _ (h.expansion x)) n

/-- Opposite modes of a real scalar field are complex conjugates at every event. -/
lemma RegularExpansion.neg_eq_conj (h : K.RegularExpansion Φ φ)
    (hr : ∀ x y, conj (Φ x y) = Φ x y) (n : ℤ) (x : SpaceTime 3) :
    φ (-n) x = conj (φ n x) := by
  have he : (fun y => conj (Φ x y)) = Φ x := funext (hr x)
  rw [← h.amplitude_eq x (-n), ← h.amplitude_eq x n]
  simpa only [he, neg_neg] using K.amplitude_conj (Φ x) (-n)

/-!
## B. Differentiation along the circle
-/

/-- Differentiating twice along the compact circle multiplies each Fourier amplitude
by minus the squared mass of its mode. -/
lemma RegularExpansion.hasSum_deriv_deriv (h : K.RegularExpansion Φ φ) (x : SpaceTime 3) (y : ℝ) :
    HasSum (fun n => (-(K.mass n : ℂ) ^ 2 * φ n x) * K.mode n y)
      (deriv (deriv (fun t : ℝ => Φ x t)) y) := by
  have hd (n : ℤ) : Differentiable ℝ (K.mode n) :=
    fun t => (K.hasDerivAt_mode n t).differentiableAt
  have he (n : ℤ) : deriv (K.mode n) = fun t => I * K.momentum n * K.mode n t :=
    funext fun t => (K.hasDerivAt_mode n t).deriv
  have hs := hasSum_deriv_deriv_of_bound (f := fun n t => φ n x * K.mode n t)
    (s := fun t : ℝ => Φ x t) (h.expansion x) (fun n => (hd n).const_mul _)
    (fun n => by
      rw [deriv_const_mul_field', he]
      exact ((hd n).const_mul _).const_mul _)
    (h.firstMoment x) (fun n t => by simp [deriv_const_mul_field, he, mass])
    (h.secondMoment x) (fun n t => by
      simp [deriv_const_mul_field', deriv_deriv_mode, abs_of_nonneg (K.mass_nonneg n)]) y
  simpa only [deriv_const_mul_field', deriv_deriv_mode, mul_assoc, mul_left_comm, mul_comm] using hs

/-!
## C. Differentiation in spacetime
-/

/-- In a Fourier expansion along the compact circle, pure second spacetime derivatives
act only on the mode amplitudes. -/
lemma RegularExpansion.hasSum_secondPartial (h : K.RegularExpansion Φ φ)
    (x : SpaceTime 3) (y : ℝ) (μ : Fin 1 ⊕ Fin 3) :
    HasSum (fun n => secondPartial (φ n) x μ * K.mode n y)
      (secondPartial (fun z => Φ z y) x μ) := by
  obtain ⟨u, hu, hb⟩ := h.bounds x μ
  have hs := hasSum_deriv_deriv_of_bound
    (f := fun n t => coordinateProfile (φ n) x μ t * K.mode n y)
    (s := coordinateProfile (fun z => Φ z y) x μ)
    (fun t => h.expansion (x + t • Lorentz.Vector.basis μ) y)
    (fun n => (h.differentiable x μ n).mul_const _)
    (fun n => by
      rw [deriv_mul_const_field']
      exact (h.differentiable_deriv x μ n).mul_const _)
    hu (fun n t => by simpa [deriv_mul_const_field] using (hb n t).1)
    hu (fun n t => by simpa [deriv_mul_const_field'] using (hb n t).2) 0
  simpa only [secondPartial, deriv_mul_const_field'] using hs

/-- The four-dimensional wave operator acts separately on each Fourier mode
of the compact circle. -/
lemma RegularExpansion.hasSum_waveOperator (h : K.RegularExpansion Φ φ)
    (x : SpaceTime 3) (y : ℝ) :
    HasSum (fun n => waveOperator (φ n) x * K.mode n y)
      (waveOperator (fun z => Φ z y) x) := by
  have hs := h.hasSum_secondPartial x y
  simp only [waveOperator, Fin.sum_univ_three, sub_mul, add_mul]
  exact (((hs (.inr 0)).add (hs (.inr 1))).add (hs (.inr 2))).sub (hs (.inl 0))

end KaluzaKleinCircle
