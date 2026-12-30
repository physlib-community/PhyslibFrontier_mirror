/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.Cosh
public import PhyslibFrontier.QFT.TwoToTwoKinematics.FixedTransferScattering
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

## iii. Table of contents

- A. The image of the open half-strip
- B. Constraints on the closure
- C. Physical boundary points
- D. Mandelstam coordinates

## iv. References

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
  let a := (transverseMass m q * c.val) ^ 2 + (transverseMass n q * c.val) ^ 2
  let b := 2 * (transverseMass m q * c.val) * (transverseMass n q * c.val)
  have hb : 0 < b := by
    have := c.pos
    have := transverseMass_pos q hm
    have := transverseMass_pos q hn
    dsimp [b]
    positivity
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨fun _ h => (mandelstam_im_pos_and_neg_of_mem_fixedTransferStrip c q hm hn h).1, ?_, ?_⟩
  · intro K hK L hL he
    obtain ⟨z, hz, rfl⟩ := (mem_fixedTransferStrip_iff c q).mp hK
    obtain ⟨w, hw, rfl⟩ := (mem_fixedTransferStrip_iff c q).mp hL
    simp only [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh,
      add_right_inj] at he
    exact congrArg _ (Complex.injOn_cosh hz hw (mul_left_cancel₀ hb' he))
  · intro s hs
    have hp : 0 < ((s - a) / (b : ℂ)).im := by
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hs hb
    obtain ⟨z, hz, he⟩ := Complex.bijOn_cosh.surjOn hp
    refine ⟨_, (mem_fixedTransferStrip_iff c q).mpr ⟨z, hz, rfl⟩, ?_⟩
    dsimp only
    rw [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh, he,
      mul_div_cancel₀ _ hb', add_sub_cancel]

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

end

end TwoToTwoKinematics
