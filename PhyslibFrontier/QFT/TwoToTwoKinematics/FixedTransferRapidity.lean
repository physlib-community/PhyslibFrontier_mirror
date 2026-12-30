/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import PhyslibFrontier.QFT.TwoToTwoKinematics.FixedTransferStrip
/-!

# Relative rapidity as a function of the s invariant

## i. Overview

For elastic scattering at fixed momentum transfer the s invariant is affine in
the hyperbolic cosine of the relative rapidity. For positive masses we invert
this relation on the upper half-plane. The branch has positive real part and
imaginary part between zero and π. Its limits on the two physical rays recover
real scattering in the s and u channels. We exclude the endpoints where the
derivative of the forward map vanishes.

This change of variable concerns kinematics only. It does not establish
analyticity of a scattering amplitude.

## ii. Key results

- `TwoToTwoKinematics.analyticOnNhd_fixedTransferRapidity` gives the analytic branch.
- `TwoToTwoKinematics.tendsto_fixedTransferRapidity` controls its physical limits.

## iii. Table of contents

- A. The inverse branch
- B. Limits and analyticity
- C. Scattering in the s coordinate

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

noncomputable section

open Lorentz ComplexVector Set Filter Topology
open scoped Real

/-!

## A. The inverse branch

-/

/-- Relative rapidity for elastic scattering of positive masses `m` and `n` at
light speed `c` and transverse momentum `q * c.val`, as a function of the s invariant
in the upper half-plane. The branch has positive real part and imaginary part
strictly between zero and π. Values outside this domain are unspecified. -/
def fixedTransferRapidity (c : SpeedOfLight) (m n q : ℝ) : ℂ → ℂ :=
  Function.invFunOn (fun z => (fixedTransferScattering c m n q z).mandelstam 0 1)
    {z | 0 < z.re ∧ z.im ∈ Ioo 0 π}

variable (c : SpeedOfLight) {m n : ℝ} (q : ℝ) (hm : 0 < m) (hn : 0 < n)
  {z s : ℂ}

include hm hn

/-- At fixed transfer for positive masses, inverting the s invariant recovers any
relative rapidity with positive real part and imaginary part strictly between zero and π. -/
lemma fixedTransferRapidity_mandelstam (hz : 0 < z.re) (hi : z.im ∈ Ioo 0 π) :
    fixedTransferRapidity c m n q ((fixedTransferScattering c m n q z).mandelstam 0 1) = z :=
  (bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn).invOn_invFunOn.1 ⟨hz, hi⟩

/-- For positive masses the fixed-transfer rapidity above the real s axis has
positive real part and imaginary part strictly between zero and π. -/
lemma fixedTransferRapidity_mem (hs : 0 < s.im) :
    0 < (fixedTransferRapidity c m n q s).re ∧
      (fixedTransferRapidity c m n q s).im ∈ Ioo 0 π :=
  Function.invFunOn_mem ((bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn).surjOn hs)

/-- The fixed-transfer rapidity realizes the prescribed upper half-plane s invariant
for positive masses. -/
lemma mandelstam_fixedTransferRapidity (hs : 0 < s.im) :
    (fixedTransferScattering c m n q (fixedTransferRapidity c m n q s)).mandelstam 0 1 = s :=
  (bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn).invOn_invFunOn.2 hs

/-!

## B. Limits and analyticity

-/

private lemma fixedTransferRapidity_eventually_eq (hz : 0 < z.re) (hi : z.im ∈ Icc 0 π) :
    ∀ᶠ w in 𝓝 z, 0 < ((fixedTransferScattering c m n q w).mandelstam 0 1).im →
      fixedTransferRapidity c m n q ((fixedTransferScattering c m n q w).mandelstam 0 1) = w := by
  have hp := Real.pi_pos
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz),
    Complex.continuous_im.continuousAt.eventually
      (Ioo_mem_nhds (show -π < z.im by linarith [hi.1])
        (show z.im < 2 * π by linarith [hi.2]))] with w hw hb
  intro h
  rw [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh, Complex.add_im,
    Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.cosh_im] at h
  have hs := pos_of_mul_pos_right (pos_of_mul_pos_right h
    (two_mul_transverseMass_mul_transverseMass_pos c q hm hn).le)
    (Real.sinh_nonneg_iff.mpr (le_of_lt hw))
  apply fixedTransferRapidity_mandelstam c q hm hn hw
  refine ⟨lt_of_not_ge fun h₀ => hs.not_ge
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le h₀ hb.1.le), lt_of_not_ge fun hπ => ?_⟩
  have h' := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hπ)
    (show w.im - π ≤ π by linarith [hb.2])
  rw [Real.sin_sub_pi] at h'
  linarith

/-- For any target rapidity with positive real part and imaginary part between zero and π
inclusive, the relative rapidity obtained by inverting the fixed-transfer s invariant for
positive masses approaches the target
as s approaches its corresponding value from the upper half-plane. -/
lemma tendsto_fixedTransferRapidity (hz : 0 < z.re) (hi : z.im ∈ Icc 0 π) :
    Tendsto (fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1)) (𝓝 z) := by
  have hd := hasStrictDerivAt_mandelstam_fixedTransferScattering_zero_one
    (m := m) (n := n) c q z
  have hne := deriv_mandelstam_fixedTransferScattering_zero_one_ne_zero c q hm hn hz
  rw [hd.hasDerivAt.deriv] at hne
  intro U hU
  rw [mem_map, mem_nhdsWithin_iff_eventually]
  rw [← hd.map_nhds_eq hne, eventually_map]
  filter_upwards [fixedTransferRapidity_eventually_eq c q hm hn hz hi, hU] with w hw hu
  exact fun h => Set.mem_preimage.mpr ((hw h).symm ▸ hu)

/-- For positive masses the fixed-transfer relative rapidity is continuous as a
function of the s invariant in the upper half-plane. -/
lemma continuousAt_fixedTransferRapidity (hs : 0 < s.im) :
    ContinuousAt (fixedTransferRapidity c m n q) s := by
  obtain ⟨hr, hi⟩ := fixedTransferRapidity_mem c q hm hn hs
  have h := tendsto_fixedTransferRapidity c q hm hn hr (Ioo_subset_Icc_self hi)
  rw [mandelstam_fixedTransferRapidity c q hm hn hs,
    nhdsWithin_eq_nhds.mpr ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hs)] at h
  exact h

/-- The fixed-transfer rapidity for positive masses is holomorphic in the
upper half of the s plane. -/
lemma analyticOnNhd_fixedTransferRapidity :
    AnalyticOnNhd ℂ (fixedTransferRapidity c m n q) {v | 0 < v.im} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_im)
  intro v hv
  have hr := (fixedTransferRapidity_mem c q hm hn hv).1
  have hd := hasStrictDerivAt_mandelstam_fixedTransferScattering_zero_one
    (m := m) (n := n) c q (fixedTransferRapidity c m n q v)
  have hne := deriv_mandelstam_fixedTransferScattering_zero_one_ne_zero c q hm hn hr
  rw [hd.hasDerivAt.deriv] at hne
  refine (hd.of_local_left_inverse (continuousAt_fixedTransferRapidity c q hm hn hv)
    hne ?_).hasDerivAt.differentiableAt.differentiableWithinAt
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hv)] with w hw
  exact mandelstam_fixedTransferRapidity c q hm hn hw

/-!

## C. Scattering in the s coordinate

-/

/-- At fixed transfer for positive masses, a quantity holomorphic in relative rapidity
for positive real part and imaginary part strictly between zero and π is holomorphic
in the upper half of the s plane when expressed as a function of the s invariant. -/
lemma analyticOnNhd_comp_fixedTransferRapidity {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {w | 0 < w.re ∧ w.im ∈ Ioo 0 π}) :
    AnalyticOnNhd ℂ (F ∘ fixedTransferRapidity c m n q) {v | 0 < v.im} :=
  hF.comp (analyticOnNhd_fixedTransferRapidity c q hm hn)
    (fun _ hv => fixedTransferRapidity_mem c q hm hn hv)

/-- For positive masses each momentum component of the elastic parametrization
`fixedTransferScattering` at fixed transfer is holomorphic
in the upper half of the s plane. -/
lemma analyticOnNhd_fixedTransferScattering_momentum_fixedTransferRapidity
    (i : Fin 4) (μ : Fin 1 ⊕ Fin 3) :
    AnalyticOnNhd ℂ (fun v => ((fixedTransferScattering c m n q
      (fixedTransferRapidity c m n q v)).momentum i).val μ) {v | 0 < v.im} := by
  exact analyticOnNhd_comp_fixedTransferRapidity c q hm hn
    (fun w _ => (differentiable_fixedTransferScattering_momentum c m n q i μ).analyticAt w)

/-- For any target rapidity with positive real part and imaginary part between zero and π
inclusive, the relative rapidity obtained by inverting the fixed-transfer s invariant for
positive masses approaches the target from inside the open half-strip
as s approaches its corresponding value from the upper half-plane. -/
lemma tendsto_fixedTransferRapidity_nhdsWithin (hz : 0 < z.re) (hi : z.im ∈ Icc 0 π) :
    Tendsto (fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1))
      (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_fixedTransferRapidity c q hm hn hz hi, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact fixedTransferRapidity_mem c q hm hn hv

/-- For positive masses at fixed transfer, at any rapidity with positive real part and
imaginary part from zero to π inclusive, a quantity has a given limit from inside the open
half-strip exactly when its expression in s has that limit from the upper half-plane at the
corresponding invariant. -/
lemma tendsto_comp_fixedTransferRapidity_iff (hz : 0 < z.re) (hi : z.im ∈ Icc 0 π)
    (F : ℂ → ℂ) (a : ℂ) :
    Tendsto (F ∘ fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1)) (𝓝 a) ↔
    Tendsto F (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) (𝓝 a) := by
  refine ⟨fun h => ?_, fun h => h.comp (tendsto_fixedTransferRapidity_nhdsWithin c q hm hn hz hi)⟩
  have hd := hasStrictDerivAt_mandelstam_fixedTransferScattering_zero_one
    (m := m) (n := n) c q z
  have ht := hd.hasDerivAt.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    (bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn).mapsTo
  apply (h.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact congrArg F (fixedTransferRapidity_mandelstam c q hm hn hw.1 hw.2)

/-- For positive masses the boundary limit of the elastic parametrization
`fixedTransferScattering` from the upper s half-plane gives the physical s-channel
momenta at positive real relative rapidity. -/
lemma tendsto_fixedTransferScattering_fixedTransferRapidity {x : ℝ} (hx : 0 < x) :
    Tendsto (fixedTransferScattering c m n q ∘ fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q x).mandelstam 0 1))
      (𝓝 (fixedTransferScattering c m n q x)) := by
  apply (continuous_fixedTransferScattering c m n q).continuousAt.tendsto.comp
  exact tendsto_fixedTransferRapidity c q hm hn (by simpa using hx)
    (by simp [Real.pi_pos.le])

/-- For positive masses the boundary limit of the elastic parametrization
`fixedTransferScattering` from the upper s half-plane gives the physical u-channel
momenta at imaginary rapidity π and positive real rapidity. -/
lemma tendsto_fixedTransferScattering_fixedTransferRapidity_add_pi_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fixedTransferScattering c m n q ∘ fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}]
        ((fixedTransferScattering c m n q (x + π * Complex.I)).mandelstam 0 1))
      (𝓝 (fixedTransferScattering c m n q (x + π * Complex.I))) := by
  apply (continuous_fixedTransferScattering c m n q).continuousAt.tendsto.comp
  exact tendsto_fixedTransferRapidity c q hm hn (by simpa using hx)
    (by simp [Real.pi_pos.le])

end

end TwoToTwoKinematics
