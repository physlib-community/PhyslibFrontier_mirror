/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.FixedTransferRapidityExtension
/-!

# Physical boundary points of the fixed-transfer rapidity strip

## i. Overview

Consider elastic scattering at fixed transfer with positive real part of the
relative rapidity. We take the image in complex momentum space of the open
half-strip between imaginary rapidities zero and π. This image is connected.
For positive masses it avoids real momenta, but its closure meets both the
physical s-channel and the physical u-channel, even at zero real rapidity.

For positive masses the s invariant parametrizes this image bijectively over the
upper half-plane. The u invariant does the same over the lower half-plane.

The boundary here is in conserved momentum space. We do not assert that the
image is open there or that an amplitude is analytic along it.

## ii. Key results

- `TwoToTwoKinematics.isConnected_fixedTransferStrip` gives a connected continuation set.
- `TwoToTwoKinematics.closure_fixedTransferStrip_subset` controls the shell and transfer.
- `TwoToTwoKinematics.fixedTransferScattering_mem_frontier_fixedTransferStrip` and
  `TwoToTwoKinematics.fixedTransferScattering_add_pi_mul_I_mem_frontier_fixedTransferStrip`
  place both physical edges on its boundary.

- `TwoToTwoKinematics.bijOn_mandelstam_zero_one_fixedTransferStrip` gives the s coordinate.
- `TwoToTwoKinematics.bijOn_mandelstam_zero_three_fixedTransferStrip` gives the u coordinate.

- `TwoToTwoKinematics.bijOn_mandelstam_zero_one_closure_fixedTransferStrip` identifies
  the closed momentum strip with the closed upper half-plane via the s invariant.

## iii. Table of contents

- A. The image of the open half-strip
- B. Constraints on the closure
- C. Physical boundary points
- D. Mandelstam coordinates
- E. The closed momentum strip

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I.B, the continuation in the upper
  half-plane of `s` at fixed negative `t`.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section II.D, the physical regions of the
  s-, t- and u-channels.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S2.SS4>. [ref: mizera2021_crossing]
* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  analytic continuation of the amplitudes of the three processes.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]

-/

@[expose] public section

namespace TwoToTwoKinematics

noncomputable section

open Lorentz ComplexVector Set
open scoped Real

/-!

## A. The image of the open half-strip

-/

/-- Complex elastic kinematics for masses `m` and `n` at light speed `c` with
transverse momentum `q * c.val`. The relative rapidity has positive real part and
imaginary part strictly between zero and π. -/
def fixedTransferStrip (c : SpeedOfLight) (m n q : ℝ) : Set (TwoToTwoKinematics ComplexVector) :=
  (fun p : ℝ × ℝ => fixedTransferScattering c m n q (p.1 + p.2 * Complex.I)) ''
    (Ioi 0 ×ˢ Ioo 0 π)

variable (c : SpeedOfLight) (m n q : ℝ)

/-- At fixed transfer, relative rapidities with positive real part and imaginary part
strictly between zero and π give a connected set of complex kinematics. -/
lemma isConnected_fixedTransferStrip : IsConnected (fixedTransferStrip c m n q) :=
  (isConnected_Ioi.prod (isConnected_Ioo Real.pi_pos)).image _
    (continuous_fixedTransferScattering_ofReal_add_mul_I c m n q).continuousOn

variable {m n} {K : TwoToTwoKinematics ComplexVector}

lemma mem_fixedTransferStrip_iff : K ∈ fixedTransferStrip c m n q ↔
    ∃ z : ℂ, (0 < z.re ∧ z.im ∈ Ioo 0 π) ∧ fixedTransferScattering c m n q z = K := by
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    refine ⟨x + y * Complex.I, ?_, rfl⟩
    simpa using (show 0 < x ∧ y ∈ Ioo 0 π from h)
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z.re, z.im), hz, congrArg (fixedTransferScattering c m n q) (Complex.re_add_im z)⟩

/-- For positive masses at fixed transfer, the s-channel and u-channel Mandelstam invariants
have positive and negative imaginary parts, respectively, when the relative rapidity has
positive real part and imaginary part strictly between zero and π. -/
lemma mandelstam_im_pos_and_neg_of_mem_fixedTransferStrip (hm : 0 < m) (hn : 0 < n)
    (hK : K ∈ fixedTransferStrip c m n q) :
    0 < (K.mandelstam 0 1).im ∧ (K.mandelstam 0 3).im < 0 := by
  obtain ⟨⟨x, y⟩, hx, rfl⟩ := hK
  exact ⟨mandelstam_fixedTransferScattering_zero_one_im_pos c q hm hn hx.1 hx.2,
    mandelstam_fixedTransferScattering_zero_three_im_neg c q hm hn hx.1 hx.2⟩

/-- For massive particles at fixed transfer, no configuration is real when the relative
rapidity has positive real part and imaginary part strictly between zero and π. -/
lemma disjoint_fixedTransferStrip_range_map_ofReal (hm : 0 < m) (hn : 0 < n) :
    Disjoint (fixedTransferStrip c m n q) (range (map ofReal)) := by
  rw [Set.disjoint_left]
  rintro _ hK ⟨P, rfl⟩
  have h := (mandelstam_im_pos_and_neg_of_mem_fixedTransferStrip c q hm hn hK).1
  simp [mandelstam_map_ofReal] at h

/-!

## B. Constraints on the closure

-/

variable (m n)

/-- Limits of fixed-transfer configurations with relative rapidity of positive real part
and imaginary part strictly between zero and π remain on shell at the same transfer. -/
lemma closure_fixedTransferStrip_subset : closure (fixedTransferStrip c m n q) ⊆
    {K | K.IsOnShell c ![m, n, m, n]} ∩ {K | K.mandelstam 0 2 = -(2 * ↑(q * c.val)) ^ 2} := by
  apply closure_minimal _ ((isClosed_isOnShell c _).inter (isClosed_mandelstam_eq 0 2 _))
  rintro _ ⟨p, _, rfl⟩
  exact ⟨isOnShell_fixedTransferScattering c m n q _,
    mandelstam_fixedTransferScattering_zero_two c m n q _⟩

/-- At fixed transfer, each relative rapidity with nonnegative real part and imaginary part
between zero and π inclusive gives a limit of configurations with positive real rapidity
and imaginary rapidity strictly between zero and π. -/
lemma fixedTransferScattering_mem_closure_fixedTransferStrip {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ∈ Icc 0 π) :
    fixedTransferScattering c m n q (x + y * Complex.I) ∈ closure (fixedTransferStrip c m n q) := by
  apply image_closure_subset_closure_image
    (continuous_fixedTransferScattering_ofReal_add_mul_I c m n q)
  refine ⟨(x, y), ?_, rfl⟩
  rw [closure_prod_eq, closure_Ioi, closure_Ioo Real.pi_pos.ne]
  exact ⟨hx, hy⟩

/-!

## C. Physical boundary points

-/

variable {m n} (hm : 0 < m) (hn : 0 < n)

include hm hn in
lemma mem_frontier_fixedTransferStrip_of_mem_range_map_ofReal
    (hK : K ∈ closure (fixedTransferStrip c m n q)) (hr : K ∈ range (map ofReal)) :
    K ∈ frontier (fixedTransferStrip c m n q) :=
  ⟨hK, fun hi => Set.disjoint_left.mp (disjoint_fixedTransferStrip_range_map_ofReal c q hm hn)
    (interior_subset hi) hr⟩

include hm hn in
/-- For positive masses, the physical s-channel edge at imaginary rapidity zero and
nonnegative real rapidity lies on the boundary of the fixed-transfer momentum image
of relative rapidities with positive real part and imaginary part strictly between zero and π. -/
lemma fixedTransferScattering_mem_frontier_fixedTransferStrip {x : ℝ} (hx : 0 ≤ x) :
    fixedTransferScattering c m n q x ∈ frontier (fixedTransferStrip c m n q) := by
  apply mem_frontier_fixedTransferStrip_of_mem_range_map_ofReal c q hm hn
  · simpa using fixedTransferScattering_mem_closure_fixedTransferStrip c m n q hx
      (left_mem_Icc.mpr Real.pi_pos.le)
  · exact image_subset_range _ _ (fixedTransferScattering_mem_image_physicalRegion c q hm hn x)

include hm hn in
/-- For positive masses, the physical u-channel edge at imaginary rapidity π and
nonnegative real rapidity lies on the boundary of the fixed-transfer momentum image
of relative rapidities with positive real part and imaginary part strictly between zero and π. -/
lemma fixedTransferScattering_add_pi_mul_I_mem_frontier_fixedTransferStrip {x : ℝ} (hx : 0 ≤ x) :
    fixedTransferScattering c m n q (x + π * Complex.I) ∈
      frontier (fixedTransferStrip c m n q) := by
  apply mem_frontier_fixedTransferStrip_of_mem_range_map_ofReal c q hm hn
  · exact fixedTransferScattering_mem_closure_fixedTransferStrip c m n q hx
      (right_mem_Icc.mpr Real.pi_pos.le)
  · exact image_subset_range _ _
      (fixedTransferScattering_add_pi_mul_I_mem_image_physicalRegion c q hm hn x)

/-!

## D. Mandelstam coordinates

-/

include hm hn in
/-- For positive masses at fixed transfer the s invariant maps the elastic momentum
image of relative rapidities with positive real part and imaginary part strictly between
zero and π bijectively onto the upper half-plane. -/
lemma bijOn_mandelstam_zero_one_fixedTransferStrip :
    BijOn (fun K : TwoToTwoKinematics ComplexVector => K.mandelstam 0 1)
      (fixedTransferStrip c m n q) {s | 0 < s.im} := by
  have h := bijOn_mandelstam_fixedTransferScattering_zero_one c q hm hn
  refine ⟨fun _ h => (mandelstam_im_pos_and_neg_of_mem_fixedTransferStrip c q hm hn h).1, ?_, ?_⟩
  · intro K hK L hL he
    obtain ⟨z, hz, rfl⟩ := (mem_fixedTransferStrip_iff c q).mp hK
    obtain ⟨w, hw, rfl⟩ := (mem_fixedTransferStrip_iff c q).mp hL
    exact congrArg (fixedTransferScattering c m n q) (h.injOn hz hw he)
  · intro s hs
    obtain ⟨z, hz, he⟩ := h.surjOn hs
    exact ⟨_, (mem_fixedTransferStrip_iff c q).mpr ⟨z, hz, rfl⟩, he⟩

/-- The sum of the s and u invariants is fixed by the masses and transverse
momentum on the closure of the elastic momentum image of relative rapidities with
positive real part and imaginary part strictly between zero and π. -/
lemma mandelstam_zero_one_add_mandelstam_zero_three_of_mem_closure_fixedTransferStrip
    (hK : K ∈ closure (fixedTransferStrip c m n q)) :
    K.mandelstam 0 1 + K.mandelstam 0 3 =
      Complex.ofReal ((∑ i : Fin 4, (![m, n, m, n] i * c.val) ^ 2) + (2 * (q * c.val)) ^ 2) := by
  obtain ⟨hs, ht⟩ := closure_fixedTransferStrip_subset c m n q hK
  have h := IsOnShell.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three hs
  rw [show K.mandelstam 0 2 = _ from ht] at h
  rw [show algebraMap ℝ ℂ = Complex.ofRealHom from rfl, Complex.ofRealHom_eq_coe] at h
  rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination h

include hm hn in
/-- For positive masses at fixed transfer the u invariant maps the elastic momentum
image of relative rapidities with positive real part and imaginary part strictly between
zero and π bijectively onto the lower half-plane. -/
lemma bijOn_mandelstam_zero_three_fixedTransferStrip :
    BijOn (fun K : TwoToTwoKinematics ComplexVector => K.mandelstam 0 3)
      (fixedTransferStrip c m n q) {u | u.im < 0} := by
  have hs := bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn
  let a := (∑ i : Fin 4, (![m, n, m, n] i * c.val) ^ 2) + (2 * (q * c.val)) ^ 2
  have hsum : ∀ L ∈ fixedTransferStrip c m n q,
      L.mandelstam 0 1 + L.mandelstam 0 3 = (a : ℂ) := fun _ h =>
    mandelstam_zero_one_add_mandelstam_zero_three_of_mem_closure_fixedTransferStrip c q
      (subset_closure h)
  refine ⟨fun _ h => (mandelstam_im_pos_and_neg_of_mem_fixedTransferStrip c q hm hn h).2, ?_, ?_⟩
  · intro K hK L hL he
    apply hs.injOn hK hL
    dsimp only at he ⊢
    exact add_right_cancel ((hsum K hK).trans ((hsum L hL).symm.trans (by rw [he])))
  · intro u hu
    have hp : 0 < ((a : ℂ) - u).im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_pos]
      exact hu
    obtain ⟨K, hK, he⟩ := hs.surjOn hp
    refine ⟨K, hK, ?_⟩
    dsimp only at he ⊢
    linear_combination hsum K hK - he
/-!

## E. The closed momentum strip

-/

include hm hn

/-- For positive masses the extended rapidity reconstructs the momenta from the
s invariant throughout the closure of the fixed-transfer strip. -/
lemma fixedTransferScattering_fixedTransferRapidityExtension_mandelstam
    {K : TwoToTwoKinematics ComplexVector} (hK : K ∈ closure (fixedTransferStrip c m n q)) :
    fixedTransferScattering c m n q (fixedTransferRapidityExtension c m n q
      (K.mandelstam 0 1)) = K := by
  apply closure_minimal (s := fixedTransferStrip c m n q)
    (t := {L | fixedTransferScattering c m n q (fixedTransferRapidityExtension c m n q
      (L.mandelstam 0 1)) = L}) _ _ hK
  · intro L hL
    obtain ⟨w, hw, rfl⟩ := (mem_fixedTransferStrip_iff c q).mp hL
    exact congrArg (fixedTransferScattering c m n q)
      (fixedTransferRapidityExtension_mandelstam c q hm hn hw.1.le (Ioo_subset_Icc_self hw.2))
  · exact isClosed_eq ((continuous_fixedTransferScattering c m n q).comp
      ((continuous_fixedTransferRapidityExtension c q).comp (continuous_mandelstam 0 1)))
      continuous_id

/-- For positive masses the s invariant maps the closure of the fixed-transfer
momentum strip bijectively onto the closed upper half-plane. -/
lemma bijOn_mandelstam_zero_one_closure_fixedTransferStrip :
    BijOn (fun K : TwoToTwoKinematics ComplexVector => K.mandelstam 0 1)
      (closure (fixedTransferStrip c m n q)) {v | 0 ≤ v.im} := by
  have h := bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn
  let f := fixedTransferScattering c m n q ∘ fixedTransferRapidityExtension c m n q
  have hf : Continuous f := (continuous_fixedTransferScattering c m n q).comp
    (continuous_fixedTransferRapidityExtension c q)
  have hinv := @fixedTransferScattering_fixedTransferRapidityExtension_mandelstam c m n q hm hn
  refine ⟨?_, ?_, ?_⟩
  · exact closure_minimal (fun _ hK => le_of_lt (h.mapsTo hK))
      (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_mandelstam 0 1)))
  · intro K hK L hL he
    exact (hinv hK).symm.trans ((congrArg f he).trans (hinv hL))
  · intro v hv
    have hv' : v ∈ closure {w : ℂ | 0 < w.im} := by
      have ht : Continuous (fun y : ℝ => (v.re : ℂ) + y * Complex.I) := by fun_prop
      rw [← Complex.re_add_im v]
      apply closure_mono (s := (fun y : ℝ => (v.re : ℂ) + y * Complex.I) '' Ioi 0)
      · rintro _ ⟨y, hy, rfl⟩
        simpa using hy
      · exact image_closure_subset_closure_image ht ⟨v.im, by rwa [closure_Ioi], rfl⟩
    have he : MapsTo f {w | 0 < w.im} (fixedTransferStrip c m n q) := by
      intro w hw
      obtain ⟨K, hK, rfl⟩ := h.surjOn hw
      exact (show f (K.mandelstam 0 1) = K from hinv (subset_closure hK)).symm ▸ hK
    refine ⟨f v, he.closure hf hv', ?_⟩
    exact closure_minimal (s := {w : ℂ | 0 < w.im})
      (t := {w | (f w).mandelstam 0 1 = w}) (fun w hw => by
        obtain ⟨K, hK, rfl⟩ := h.surjOn hw
        exact congrArg (fun L : TwoToTwoKinematics ComplexVector => L.mandelstam 0 1)
          (hinv (subset_closure hK)))
      (isClosed_eq ((continuous_mandelstam 0 1).comp hf) continuous_id) hv'

end

end TwoToTwoKinematics
