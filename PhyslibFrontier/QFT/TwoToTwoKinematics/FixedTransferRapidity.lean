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
real scattering in the s and u channels. Section C also treats the endpoints where the
derivative of the forward map vanishes.

This change of variable concerns kinematics only. It does not establish
analyticity of a scattering amplitude.

## ii. Key results

- `TwoToTwoKinematics.analyticOnNhd_fixedTransferRapidity` gives the analytic branch.
- `TwoToTwoKinematics.tendsto_fixedTransferRapidity_nhdsWithin_of_nonneg` includes both endpoints.

## iii. Table of contents

- A. The inverse branch
- B. Comparison with the continuous extension
- C. Limits on the closed half-strip
- D. Positive real rapidity and analyticity
- E. Scattering in the s coordinate

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I.B, the continuation in the upper
  half-plane of `s` at fixed negative `t`.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section IV.A.1, a path through complex
  four-momenta along which the Mandelstam variable `s` has positive imaginary part.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]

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

lemma fixedTransferScattering_fixedTransferRapidity_mem_fixedTransferStrip (hs : 0 < s.im) :
    fixedTransferScattering c m n q (fixedTransferRapidity c m n q s) ∈
      fixedTransferStrip c m n q :=
  (mem_fixedTransferStrip_iff c q).mpr ⟨_, fixedTransferRapidity_mem c q hm hn hs, rfl⟩

/-- The fixed-transfer rapidity realizes the prescribed upper half-plane s invariant
for positive masses. -/
lemma mandelstam_fixedTransferRapidity (hs : 0 < s.im) :
    (fixedTransferScattering c m n q (fixedTransferRapidity c m n q s)).mandelstam 0 1 = s :=
  (bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn).invOn_invFunOn.2 hs

/-!

## B. Comparison with the continuous extension

-/

/-- The continuous extension agrees with the holomorphic fixed-transfer rapidity
for positive masses in the upper s half-plane. -/
lemma fixedTransferRapidityExtension_eqOn :
    EqOn (fixedTransferRapidityExtension c m n q) (fixedTransferRapidity c m n q)
      {v | 0 < v.im} := by
  intro v hv
  obtain ⟨hr, hi⟩ := fixedTransferRapidity_mem c q hm hn hv
  have h := fixedTransferRapidityExtension_mandelstam c q hm hn hr.le (Ioo_subset_Icc_self hi)
  rwa [mandelstam_fixedTransferRapidity c q hm hn hv] at h

/-!

## C. Limits on the closed half-strip

-/

/-- For positive masses at fixed transfer, as the Mandelstam invariant s approaches its value
at a target rapidity from the upper half-plane, the inverse rapidity approaches that rapidity
from inside the open right half-strip between imaginary parts zero and π, even when the target
rapidity lies on the boundary of the half-strip. -/
lemma tendsto_fixedTransferRapidity_nhdsWithin_of_nonneg (hz : 0 ≤ z.re)
    (hi : z.im ∈ Icc 0 π) :
    Tendsto (fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1))
      (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht := (continuous_fixedTransferRapidityExtension (m := m) (n := n) c q).tendsto
      ((fixedTransferScattering c m n q z).mandelstam 0 1)
    rw [fixedTransferRapidityExtension_mandelstam c q hm hn hz hi] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun _ hv => fixedTransferRapidityExtension_eqOn c q hm hn hv)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact fixedTransferRapidity_mem c q hm hn hv

/-- For positive masses at fixed transfer, a function of relative rapidity tends to a given
limit from inside the right half-strip between imaginary parts zero and π exactly when the
same function expressed in the Mandelstam invariant s tends to that limit from the upper
half-plane at the value of s for the target rapidity. -/
lemma tendsto_comp_fixedTransferRapidity_iff_of_nonneg {X : Type*} [TopologicalSpace X]
    (hz : 0 ≤ z.re) (hi : z.im ∈ Icc 0 π) (F : ℂ → X) (a : X) :
    Tendsto (F ∘ fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1)) (𝓝 a) ↔
    Tendsto F (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) (𝓝 a) := by
  refine ⟨fun h => ?_, fun h => h.comp
    (tendsto_fixedTransferRapidity_nhdsWithin_of_nonneg c q hm hn hz hi)⟩
  have hd := hasStrictDerivAt_mandelstam_fixedTransferScattering_zero_one
    (m := m) (n := n) c q z
  have ht := hd.hasDerivAt.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    (bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn).mapsTo
  apply (h.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact congrArg F (fixedTransferRapidity_mandelstam c q hm hn hw.1 hw.2)

/-- For positive masses, as the Mandelstam invariant s approaches its value at a target
rapidity from the upper half-plane, the fixed-transfer momenta approach those at that
rapidity anywhere in the closed right half-strip between imaginary parts zero and π. -/
lemma tendsto_fixedTransferScattering_fixedTransferRapidity_of_nonneg (hz : 0 ≤ z.re)
    (hi : z.im ∈ Icc 0 π) :
    Tendsto (fixedTransferScattering c m n q ∘ fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1))
      (𝓝 (fixedTransferScattering c m n q z)) :=
  (tendsto_comp_fixedTransferRapidity_iff_of_nonneg c q hm hn hz hi _ _).mpr
    (continuous_fixedTransferScattering c m n q).continuousWithinAt

/-!

## D. Positive real rapidity and analyticity

-/

/-- For any target rapidity with positive real part and imaginary part between zero and π
inclusive, the relative rapidity obtained by inverting the fixed-transfer s invariant for
positive masses approaches the target
as s approaches its corresponding value from the upper half-plane. -/
lemma tendsto_fixedTransferRapidity (hz : 0 < z.re) (hi : z.im ∈ Icc 0 π) :
    Tendsto (fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1)) (𝓝 z) :=
  (tendsto_fixedTransferRapidity_nhdsWithin_of_nonneg c q hm hn hz.le hi).mono_right
    nhdsWithin_le_nhds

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

## E. Scattering in the s coordinate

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
      (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) :=
  tendsto_fixedTransferRapidity_nhdsWithin_of_nonneg c q hm hn hz.le hi

/-- For positive masses at fixed transfer, at any rapidity with positive real part and
imaginary part from zero to π inclusive, a quantity has a given limit from inside the open
half-strip exactly when its expression in s has that limit from the upper half-plane at the
corresponding invariant. -/
lemma tendsto_comp_fixedTransferRapidity_iff (hz : 0 < z.re) (hi : z.im ∈ Icc 0 π)
    (F : ℂ → ℂ) (a : ℂ) :
    Tendsto (F ∘ fixedTransferRapidity c m n q)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1)) (𝓝 a) ↔
    Tendsto F (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) (𝓝 a) :=
  tendsto_comp_fixedTransferRapidity_iff_of_nonneg c q hm hn hz.le hi F a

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
