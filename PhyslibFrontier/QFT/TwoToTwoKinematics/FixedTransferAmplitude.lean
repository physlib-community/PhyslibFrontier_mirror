/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ConnectedLorentzSaturation
public import PhyslibFrontier.QFT.TwoToTwoKinematics.FixedTransferRapidity
/-!

# Scalar amplitudes at fixed momentum transfer

## i. Overview

Consider elastic scattering of particles of positive masses `m` and `n` at fixed
momentum transfer set by the transverse momentum scale `q * c.val`. We allow complex
rapidities with positive real part and imaginary part between zero and π. We also
allow common transformations of the external momenta by the identity component of
the complex Lorentz group. We call this region the saturated strip.

On this region a scalar amplitude invariant under these transformations depends only
on the Mandelstam variable s. We construct its representative on the upper half-plane.
We treat the amplitude as a function on all complex configurations but never constrain
its values outside the region. In particular, a boundary value means a limit from
inside, not the value assigned to a real configuration.

Analyticity along the rapidity family and existence of boundary limits are separate
physical inputs. The results here transfer these properties, not derive them from
field theory.

## ii. Key results

- `TwoToTwoKinematics.fixedTransferAmplitude_mandelstam` recovers the invariant amplitude.
- `TwoToTwoKinematics.analyticOnNhd_fixedTransferAmplitude` transfers analyticity.
- `TwoToTwoKinematics.tendsto_fixedTransferAmplitude_iff` compares upper half-plane
  limits with limits along arbitrary approaches in the saturated strip.

## iii. Table of contents

- A. The amplitude as a function of s
- B. Lorentz invariance and factorization
- C. Analyticity and boundary limits
- D. Two physical channels

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  amplitudes of the three processes as one function of `s`, `t` and `u`.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]
* Mizera, Crossing symmetry in the planar limit, section I.B, the continuation in the upper
  half-plane of `s` at fixed negative `t`.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section II.D, the physical regions of the
  s-, t- and u-channels.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S2.SS4>. [ref: mizera2021_crossing]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz ComplexVector Set Filter Topology
open scoped Real

noncomputable section

/-!

## A. The amplitude as a function of s

-/

/-- The scalar amplitude `A` evaluated at the representative in the untransformed elastic
rapidity right half-strip (positive real part and imaginary part strictly between zero and π)
for positive masses `m`, `n` and transfer `-(2 * ↑(q * c.val)) ^ 2`. The Mandelstam invariant
`s` in the upper half-plane selects the rapidity in this family. Here `c` is the speed of
light and `q * c.val` is the transverse momentum scale. Values outside this half-plane are
unspecified. -/
def fixedTransferAmplitude (c : SpeedOfLight) (m n q : ℝ)
    (A : TwoToTwoKinematics ComplexVector → ℂ) (s : ℂ) : ℂ :=
  A (fixedTransferScattering c m n q (fixedTransferRapidity c m n q s))

variable (c : SpeedOfLight) {m n : ℝ} (q : ℝ) (hm : 0 < m) (hn : 0 < n)
  {A : TwoToTwoKinematics ComplexVector → ℂ} {K : TwoToTwoKinematics ComplexVector}
  {z s a : ℂ}

lemma fixedTransferAmplitude_apply (A : TwoToTwoKinematics ComplexVector → ℂ) (s : ℂ) :
    fixedTransferAmplitude c m n q A s =
      A (fixedTransferScattering c m n q (fixedTransferRapidity c m n q s)) := rfl

include hm hn

/-- On the elastic rapidity right half-strip (positive real part and imaginary part strictly
between zero and π) at fixed momentum transfer, the representation in the Mandelstam variable
`s` reproduces the amplitude without assuming Lorentz invariance. -/
lemma fixedTransferAmplitude_mandelstam_of_mem_fixedTransferStrip
    (A : TwoToTwoKinematics ComplexVector → ℂ) (hK : K ∈ fixedTransferStrip c m n q) :
    fixedTransferAmplitude c m n q A (K.mandelstam 0 1) = A K := by
  obtain ⟨w, hw, rfl⟩ := (mem_fixedTransferStrip_iff c q).mp hK
  rw [fixedTransferAmplitude_apply, fixedTransferRapidity_mandelstam c q hm hn hw.1 hw.2]

/-- Two amplitudes agree on the elastic rapidity right half-strip (positive real part and
imaginary part strictly between zero and π) at fixed momentum transfer exactly when their
representations in the Mandelstam variable `s` agree on the upper half-plane. -/
lemma eqOn_fixedTransferAmplitude_iff {B : TwoToTwoKinematics ComplexVector → ℂ} :
    EqOn (fixedTransferAmplitude c m n q A) (fixedTransferAmplitude c m n q B)
      {v | 0 < v.im} ↔ EqOn A B (fixedTransferStrip c m n q) := by
  constructor
  · intro h K hK
    rw [← fixedTransferAmplitude_mandelstam_of_mem_fixedTransferStrip c q hm hn A hK,
      ← fixedTransferAmplitude_mandelstam_of_mem_fixedTransferStrip c q hm hn B hK]
    exact h ((bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn).mapsTo hK)
  · intro h s hs
    exact h (fixedTransferScattering_fixedTransferRapidity_mem_fixedTransferStrip c q hm hn hs)

/-!

## B. Lorentz invariance and factorization

-/

/-- An amplitude on the connected complex Lorentz transforms of the elastic rapidity right
half-strip (positive real part and imaginary part strictly between zero and π) at fixed
momentum transfer has at most one representation on the upper half-plane of the Mandelstam
variable `s`. -/
lemma eqOn_fixedTransferAmplitude_of_eqOn_comp_mandelstam {F : ℂ → ℂ}
    (hF : EqOn (F ∘ fun K => K.mandelstam 0 1) A
      (connectedLorentzSaturation (fixedTransferStrip c m n q))) :
    EqOn F (fixedTransferAmplitude c m n q A) {v | 0 < v.im} := by
  intro s hs
  have h := hF (subset_connectedLorentzSaturation
    (fixedTransferScattering_fixedTransferRapidity_mem_fixedTransferStrip c q hm hn hs))
  rw [Function.comp_apply, mandelstam_fixedTransferRapidity c q hm hn hs] at h
  exact h

variable (hA : ∀ L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup,
  EqOn (fun K => A (L • K)) A (connectedLorentzSaturation (fixedTransferStrip c m n q)))

include hA in
/-- The representation in the Mandelstam variable `s` recovers a scalar amplitude invariant
under the complex Lorentz identity component on all connected complex Lorentz transforms of
the elastic rapidity right half-strip (positive real part and imaginary part strictly between
zero and π) at fixed momentum transfer. -/
lemma fixedTransferAmplitude_mandelstam
    (hK : K ∈ connectedLorentzSaturation (fixedTransferStrip c m n q)) :
    fixedTransferAmplitude c m n q A (K.mandelstam 0 1) = A K := by
  obtain ⟨L, hL, W, hW, rfl⟩ := mem_connectedLorentzSaturation_iff.mp hK
  rw [mandelstam_complexLorentzGroup_smul,
    fixedTransferAmplitude_mandelstam_of_mem_fixedTransferStrip c q hm hn A hW]
  exact (hA L hL (subset_connectedLorentzSaturation hW)).symm

/-- On the connected complex Lorentz transforms of the elastic rapidity right half-strip
(positive real part and imaginary part strictly between zero and π) at fixed momentum
transfer, invariance under the complex Lorentz identity component is equivalent to dependence
on the Mandelstam variable `s` alone. -/
lemma exists_eqOn_comp_mandelstam_iff :
    (∃ F : ℂ → ℂ, EqOn (F ∘ fun K => K.mandelstam 0 1) A
      (connectedLorentzSaturation (fixedTransferStrip c m n q))) ↔
      ∀ L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup,
        EqOn (fun K => A (L • K)) A (connectedLorentzSaturation (fixedTransferStrip c m n q)) := by
  constructor
  · rintro ⟨F, hF⟩ L hL K hK
    have h := hF ((smul_mem_connectedLorentzSaturation_iff hL).mpr hK)
    rw [Function.comp_apply, mandelstam_complexLorentzGroup_smul] at h
    exact h.symm.trans (hF hK)
  · exact fun h => ⟨fixedTransferAmplitude c m n q A,
      fun _ hK => fixedTransferAmplitude_mandelstam c q hm hn h hK⟩

/-!

## C. Analyticity and boundary limits

-/

/-- Analyticity in the elastic rapidity right half-strip (positive real part and imaginary
part strictly between zero and π) at fixed momentum transfer implies analyticity in the
Mandelstam variable `s` throughout the upper half-plane. -/
lemma analyticOnNhd_fixedTransferAmplitude
    (h : AnalyticOnNhd ℂ (A ∘ fixedTransferScattering c m n q)
      {w | 0 < w.re ∧ w.im ∈ Ioo 0 π}) :
    AnalyticOnNhd ℂ (fixedTransferAmplitude c m n q A) {v | 0 < v.im} :=
  analyticOnNhd_comp_fixedTransferRapidity c q hm hn h

include hA

/-- For an invariant elastic amplitude at fixed transfer and a rapidity in the closed right
half-strip between imaginary parts zero and π, the upper half-plane limit at the corresponding
Mandelstam `s` is equivalent to the same momentum limit at any connected complex Lorentz
transform of the configuration, allowing all such transforms from the half-strip interior. -/
lemma tendsto_fixedTransferAmplitude_iff (hz : 0 ≤ z.re) (hi : z.im ∈ Icc 0 π)
    {L : complexLorentzGroup} (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup) :
    Tendsto (fixedTransferAmplitude c m n q A)
      (𝓝[{v : ℂ | 0 < v.im}] ((fixedTransferScattering c m n q z).mandelstam 0 1)) (𝓝 a) ↔
    Tendsto A (𝓝[connectedLorentzSaturation (fixedTransferStrip c m n q)]
      (L • fixedTransferScattering c m n q z)) (𝓝 a) := by
  constructor
  · intro h
    have hs := (continuous_mandelstam 0 1).continuousWithinAt.tendsto_nhdsWithin
      (x := L • fixedTransferScattering c m n q z)
      (mapsTo_mandelstam_zero_one_connectedLorentzSaturation_fixedTransferStrip c q hm hn)
    rw [mandelstam_complexLorentzGroup_smul] at hs
    apply (h.comp hs).congr'
    exact eventually_mem_nhdsWithin.mono fun _ hK =>
      fixedTransferAmplitude_mandelstam c q hm hn hA hK
  · intro h
    have ht := Tendsto.const_smul
      (tendsto_fixedTransferScattering_fixedTransferRapidity_of_nonneg c q hm hn hz hi) L
    have hmem : ∀ᶠ v in 𝓝[{v : ℂ | 0 < v.im}]
        ((fixedTransferScattering c m n q z).mandelstam 0 1),
        L • fixedTransferScattering c m n q (fixedTransferRapidity c m n q v) ∈
          connectedLorentzSaturation (fixedTransferStrip c m n q) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (smul_mem_connectedLorentzSaturation_iff hL).mpr (subset_connectedLorentzSaturation
        (fixedTransferScattering_fixedTransferRapidity_mem_fixedTransferStrip c q hm hn hv))
    apply (h.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hmem⟩)).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hA L hL (subset_connectedLorentzSaturation
      (fixedTransferScattering_fixedTransferRapidity_mem_fixedTransferStrip c q hm hn hv))

/-- For any target rapidity in the closed right half-strip, an invariant elastic amplitude’s
fixed-transfer limit through rapidities with positive real part and imaginary part strictly
between zero and π also holds as momenta approach any connected complex Lorentz transform
of the target configuration through all such transforms of interior configurations. -/
lemma tendsto_of_tendsto_comp_fixedTransferScattering (hz : 0 ≤ z.re) (hi : z.im ∈ Icc 0 π)
    {L : complexLorentzGroup} (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup)
    (h : Tendsto (A ∘ fixedTransferScattering c m n q)
      (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] z) (𝓝 a)) :
    Tendsto A (𝓝[connectedLorentzSaturation (fixedTransferStrip c m n q)]
      (L • fixedTransferScattering c m n q z)) (𝓝 a) :=
  (tendsto_fixedTransferAmplitude_iff c q hm hn hA hz hi hL).mp
    ((tendsto_comp_fixedTransferRapidity_iff_of_nonneg c q hm hn hz hi
      (A ∘ fixedTransferScattering c m n q) a).mpr h)

/-!

## D. Two physical channels

The real rapidity edge describes the s channel. The edge at imaginary part π describes
the u channel. The two boundary data below are parametrized by nonnegative real rapidity,
not by the channel energies. Both limits use the same side of the s plane.

-/

/-- If a fixed-transfer elastic scalar amplitude invariant under the complex Lorentz identity
component is analytic for complex rapidities with positive real part and imaginary part
strictly between zero and π, its assumed s- and u-channel limits are boundary values of a
single representation of the amplitude analytic in the upper half-plane of Mandelstam `s`. -/
lemma exists_analyticOnNhd_eqOn_comp_mandelstam_of_tendsto_comp_fixedTransferScattering
    {B D : ℝ → ℂ}
    (ha : AnalyticOnNhd ℂ (A ∘ fixedTransferScattering c m n q)
      {w | 0 < w.re ∧ w.im ∈ Ioo 0 π})
    (hs : ∀ x : ℝ, 0 ≤ x → Tendsto (A ∘ fixedTransferScattering c m n q)
      (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] (x : ℂ)) (𝓝 (B x)))
    (hu : ∀ x : ℝ, 0 ≤ x → Tendsto (A ∘ fixedTransferScattering c m n q)
      (𝓝[{w : ℂ | 0 < w.re ∧ w.im ∈ Ioo 0 π}] (x + π * Complex.I)) (𝓝 (D x))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {v | 0 < v.im} ∧
      EqOn (F ∘ fun K => K.mandelstam 0 1) A
        (connectedLorentzSaturation (fixedTransferStrip c m n q)) ∧
      ∀ x : ℝ, 0 ≤ x →
        Tendsto F (𝓝[{v : ℂ | 0 < v.im}]
          ((fixedTransferScattering c m n q x).mandelstam 0 1)) (𝓝 (B x)) ∧
        Tendsto F (𝓝[{v : ℂ | 0 < v.im}]
          ((fixedTransferScattering c m n q (x + π * Complex.I)).mandelstam 0 1)) (𝓝 (D x)) := by
  refine ⟨fixedTransferAmplitude c m n q A, analyticOnNhd_fixedTransferAmplitude c q hm hn ha,
    fun _ hK => fixedTransferAmplitude_mandelstam c q hm hn hA hK, fun x hx => ?_⟩
  constructor
  · exact (tendsto_comp_fixedTransferRapidity_iff_of_nonneg c q hm hn (z := x) hx
      (by simp [Real.pi_pos.le]) (A ∘ fixedTransferScattering c m n q) _).mpr (hs x hx)
  · exact (tendsto_comp_fixedTransferRapidity_iff_of_nonneg c q hm hn
      (z := x + π * Complex.I) (by simpa using hx) (by simp [Real.pi_pos.le])
      (A ∘ fixedTransferScattering c m n q) _).mpr (hu x hx)

end

end TwoToTwoKinematics
