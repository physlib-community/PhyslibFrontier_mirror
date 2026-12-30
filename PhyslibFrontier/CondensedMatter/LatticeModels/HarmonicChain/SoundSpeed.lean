/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.HarmonicChain.Dispersion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
/-!

# Sound speed of the monatomic harmonic chain

## i. Overview

The long-wavelength phase speed bounds the magnitude of the group velocity throughout
the acoustic branch. At each zero of the frequency the two one-sided slopes are opposite
and have magnitude equal to the sound speed. Even across these cusps the same speed bounds
all secant slopes. This sound cone concerns wave packet velocities, not strict support
of arbitrary lattice disturbances.

## ii. Key results

- `HarmonicChain.soundSpeed` : the speed of sound in the chain.
- `HarmonicChain.tendsto_dispersion_div_abs` : linear dispersion at long wavelengths.
- `HarmonicChain.abs_dispersion_sub_le` : the global frequency difference bound.
- `HarmonicChain.abs_deriv_dispersion_le` : the group speed bound.

## iii. Table of contents

- A. Sound speed and frequency differences
- B. Long wavelengths and acoustic cusps
- C. Group velocity

## iv. References

* David Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public noncomputable section

open Real Filter Topology

namespace Physlib.CondensedMatter.HarmonicChain

variable (C : HarmonicChain)

/-!

## A. Sound speed and frequency differences

-/

/-- The speed of sound in the monatomic harmonic chain. -/
def soundSpeed : ℝ := C.spacing * √(C.springConstant / C.mass)

/-- The sound speed of the monatomic harmonic chain is the lattice spacing times the square
root of the spring constant divided by the mass of one atom. -/
lemma soundSpeed_eq : C.soundSpeed = C.spacing * √(C.springConstant / C.mass) := rfl

/-- The sound speed of the monatomic harmonic chain is strictly positive. -/
lemma soundSpeed_pos : 0 < C.soundSpeed :=
  mul_pos C.spacing_pos (sqrt_pos.2 (div_pos C.springConstant_pos C.mass_pos))

/-- The frequency difference between two modes of the monatomic harmonic chain is bounded
by the sound speed times their separation in wavenumber. -/
lemma abs_dispersion_sub_le (k q : ℝ) :
    |C.dispersion k - C.dispersion q| ≤ C.soundSpeed * |k - q| := by
  rw [dispersion_eq, dispersion_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * √(C.springConstant / C.mass) by positivity)]
  calc
    _ ≤ 2 * √(C.springConstant / C.mass) * |k * C.spacing / 2 - q * C.spacing / 2| :=
      mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans (abs_sin_sub_sin_le _ _))
        (by positivity)
    _ = _ := by
      rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos C.spacing_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), soundSpeed_eq]
      ring

/-!

## B. Long wavelengths and acoustic cusps

-/

private lemma hasDerivAt_sin_half (k : ℝ) :
    HasDerivAt (fun q => sin (q * C.spacing / 2))
      (cos (k * C.spacing / 2) * (C.spacing / 2)) k := by
  simpa using (((hasDerivAt_id' k).mul_const C.spacing).div_const 2).sin

/-- The acoustic branch of the monatomic harmonic chain opens with the sound speed at every
zero of the frequency. -/
lemma tendsto_dispersion_div_abs_of_sin_eq_zero {k : ℝ} (hk : sin (k * C.spacing / 2) = 0) :
    Tendsto (fun h => C.dispersion (k + h) / |h|) (𝓝[≠] 0) (𝓝 C.soundSpeed) := by
  have hc : |cos (k * C.spacing / 2)| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, cos_sq', hk]
    norm_num
  have ht := (C.hasDerivAt_sin_half k).tendsto_slope_zero.abs.const_mul
    (2 * √(C.springConstant / C.mass))
  rw [abs_mul, hc, one_mul, abs_of_pos (half_pos C.spacing_pos),
    show 2 * √(C.springConstant / C.mass) * (C.spacing / 2) = C.soundSpeed by
      rw [soundSpeed_eq]; ring] at ht
  refine ht.congr' (Eventually.of_forall fun h => ?_)
  dsimp only
  rw [smul_eq_mul, hk, sub_zero, abs_mul, abs_inv, dispersion_eq, div_eq_mul_inv]
  ring

/-- The phase speed of the monatomic harmonic chain tends to its long-wavelength sound speed. -/
lemma tendsto_dispersion_div_abs :
    Tendsto (fun k => C.dispersion k / |k|) (𝓝[≠] 0) (𝓝 C.soundSpeed) := by
  simpa using C.tendsto_dispersion_div_abs_of_sin_eq_zero (k := 0) (by simp)

/-- The right slope of the monatomic harmonic chain dispersion at a cusp is the sound speed. -/
lemma tendsto_dispersion_slope_right {k : ℝ} (hk : sin (k * C.spacing / 2) = 0) :
    Tendsto (fun h => (C.dispersion (k + h) - C.dispersion k) / h)
      (𝓝[>] 0) (𝓝 C.soundSpeed) := by
  refine ((C.tendsto_dispersion_div_abs_of_sin_eq_zero hk).mono_left
    (nhdsGT_le_nhdsNE 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [abs_of_pos hh, C.dispersion_eq k, hk, abs_zero, mul_zero, sub_zero]

/-- The left slope of the monatomic harmonic chain dispersion at a cusp is the negative
of the sound speed. -/
lemma tendsto_dispersion_slope_left {k : ℝ} (hk : sin (k * C.spacing / 2) = 0) :
    Tendsto (fun h => (C.dispersion (k + h) - C.dispersion k) / h)
      (𝓝[<] 0) (𝓝 (-C.soundSpeed)) := by
  refine ((C.tendsto_dispersion_div_abs_of_sin_eq_zero hk).neg.mono_left
    (nhdsLT_le_nhdsNE 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [abs_of_neg hh, div_neg, neg_neg, C.dispersion_eq k, hk, abs_zero, mul_zero, sub_zero]

/-!

## C. Group velocity

-/

/-- Away from cusps, the group velocity of the monatomic harmonic chain is a cosine
whose prefactor has the magnitude of the sound speed and the sign of the sine in the
dispersion relation. -/
lemma hasDerivAt_dispersion {k : ℝ} (hk : sin (k * C.spacing / 2) ≠ 0) :
    HasDerivAt C.dispersion
      (if 0 < sin (k * C.spacing / 2) then C.soundSpeed * cos (k * C.spacing / 2)
       else -(C.soundSpeed * cos (k * C.spacing / 2))) k := by
  have hd := C.hasDerivAt_sin_half k
  have ht := hd.continuousAt
  rcases hk.lt_or_gt with h | h
  · simp only [h.not_gt, ↓reduceIte]
    convert (hd.neg.const_mul (2 * √(C.springConstant / C.mass))).congr_of_eventuallyEq
      (f₁ := C.dispersion) (by
        filter_upwards [ht.eventually (gt_mem_nhds h)] with q hq
        rw [dispersion_eq, abs_of_neg hq, Pi.neg_apply]) using 1
    rw [soundSpeed_eq]
    ring
  · simp only [h, ↓reduceIte]
    convert (hd.const_mul (2 * √(C.springConstant / C.mass))).congr_of_eventuallyEq
      (f₁ := C.dispersion) (by
        filter_upwards [ht.eventually (lt_mem_nhds h)] with q hq
        rw [dispersion_eq, abs_of_pos hq]) using 1
    rw [soundSpeed_eq]
    ring

/-- Group speed in the monatomic harmonic chain never exceeds its sound speed.
At acoustic cusps `deriv` returns zero by convention. -/
lemma abs_deriv_dispersion_le (k : ℝ) : |deriv C.dispersion k| ≤ C.soundSpeed := by
  by_cases hk : sin (k * C.spacing / 2) = 0
  · have hn : ¬ DifferentiableAt ℝ C.dispersion k := by
      intro hd
      have ht := hd.hasDerivAt.tendsto_slope_zero
      simp only [smul_eq_mul, ← div_eq_inv_mul] at ht
      have hr := tendsto_nhds_unique (ht.mono_left (nhdsGT_le_nhdsNE 0))
        (C.tendsto_dispersion_slope_right hk)
      have hl := tendsto_nhds_unique (ht.mono_left (nhdsLT_le_nhdsNE 0))
        (C.tendsto_dispersion_slope_left hk)
      linarith [C.soundSpeed_pos]
    rw [deriv_zero_of_not_differentiableAt hn, abs_zero]
    exact C.soundSpeed_pos.le
  rw [(C.hasDerivAt_dispersion hk).deriv]
  split <;> simp only [abs_neg, abs_mul, abs_of_pos C.soundSpeed_pos] <;>
    exact mul_le_of_le_one_right C.soundSpeed_pos.le (abs_cos_le_one _)

end Physlib.CondensedMatter.HarmonicChain
