/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.PhysicalRegion
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.RapidityMomentum
/-!

# Forward elastic scattering at complex relative rapidity

## i. Overview

Keep the first particle at rest and vary the rapidity of the second particle.
At zero momentum transfer each outgoing momentum equals its incoming counterpart.
This lets us reverse just the second pair by translating the rapidity through an
imaginary half period. Unlike a common Lorentz transformation this changes the channel.

For positive masses the real rapidity axis lies in the physical s-channel and its
translate lies in the physical u-channel. For positive real part of rapidity the
intervening open strip takes the s invariant into the upper half-plane and the u
invariant into the lower half-plane. These are kinematic statements only. In particular
we do not assume that an amplitude is analytic throughout this strip.

## ii. Key results

- `TwoToTwoKinematics.isOnShell_forwardScattering` holds at every complex rapidity.
- `TwoToTwoKinematics.forwardScattering_add_pi_mul_I` exchanges the second pair.
- `TwoToTwoKinematics.mandelstam_forwardScattering_zero_one_im_pos` locates the s invariant.

## iii. Table of contents

- A. Complex on-shell family
- B. Physical edges
- C. Mandelstam invariants in the strip

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  analytic continuation of the amplitudes of the three processes.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]
* Mizera, Crossing symmetry in the planar limit, section II.D, the physical regions of the
  s-, t- and u-channels.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S2.SS4>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section IV.A.1, a path through complex
  four-momenta along which the Mandelstam variable `s` has positive imaginary part.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]

-/

@[expose] public section

namespace TwoToTwoKinematics

noncomputable section

open Lorentz Lorentz.ComplexVector HasMinkowskiProduct
open scoped Real Pointwise

/-!

## A. Complex on-shell family

-/

/-- Forward elastic scattering of a particle of mass `m` at rest with a particle of
mass `n` at relative rapidity `z`, with speed of light `c`. -/
def forwardScattering (c : SpeedOfLight) (m n : ℝ) (z : ℂ) : TwoToTwoKinematics ComplexVector :=
  ofIncomingOutgoing (rapidityMomentum c m 0) (rapidityMomentum c n z)
    (rapidityMomentum c m 0) (rapidityMomentum c n z) rfl

variable (c : SpeedOfLight) (m n : ℝ) (z : ℂ)

lemma forwardScattering_momentum : (forwardScattering c m n z).momentum =
    ![rapidityMomentum c m 0, rapidityMomentum c n z,
      -rapidityMomentum c m 0, -rapidityMomentum c n z] := rfl

/-- All four forward scattering momenta stay on shell for complex relative rapidity. -/
lemma isOnShell_forwardScattering :
    (forwardScattering c m n z).IsOnShell c ![m, n, m, n] := by
  rw [isOnShell_iff_complexVector_minkowskiProduct]
  intro i
  fin_cases i <;> simp [forwardScattering_momentum]

/-- Every external momentum component in forward scattering is entire in relative rapidity. -/
lemma differentiable_forwardScattering_momentum (i : Fin 4) (μ : Fin 1 ⊕ Fin 3) :
    Differentiable ℂ fun z => ((forwardScattering c m n z).momentum i).val μ := by
  fin_cases i <;> simp [forwardScattering_momentum, neg_val_apply,
    differentiable_rapidityMomentum_val]

/-- In forward elastic scattering with one particle at rest, shifting relative rapidity
by an imaginary half period exchanges the incoming and outgoing legs of the moving particle. -/
lemma forwardScattering_add_pi_mul_I :
    forwardScattering c m n (z + π * Complex.I) =
      Equiv.swap (1 : Fin 4) 3 • forwardScattering c m n z := by
  apply TwoToTwoKinematics.ext
  funext i
  rw [perm_smul_momentum, forwardScattering_momentum, forwardScattering_momentum,
    rapidityMomentum_add_pi_mul_I]
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-!

## B. Physical edges

-/

variable {m n} (hm : 0 < m) (hn : 0 < n)

include hm hn in
/-- Real relative rapidity puts forward scattering of massive particles in the s-channel. -/
lemma forwardScattering_mem_image_physicalRegion (x : ℝ) :
    forwardScattering c m n x ∈ map ofReal '' physicalRegion c ![m, n, m, n] 0 1 := by
  have hp := realPart_rapidityMomentum_mem_massShell c hm 0
  rw [Complex.ofReal_zero] at hp
  have hq := realPart_rapidityMomentum_mem_massShell c hn x
  refine ⟨(forwardScattering c m n x).map realPart, ⟨hp, hq, ?_⟩, ?_⟩
  · intro i hi hj
    fin_cases i <;> simp_all [map_momentum, forwardScattering_momentum, Set.mem_neg]
  · have h := ofReal_realPart_rapidityMomentum c m 0
    rw [Complex.ofReal_zero] at h
    apply TwoToTwoKinematics.ext
    funext i
    fin_cases i <;> simp [map_momentum, forwardScattering_momentum, h]

include hm hn in
/-- The upper edge of the rapidity strip gives physical u-channel forward scattering
for positive masses. -/
lemma forwardScattering_add_pi_mul_I_mem_image_physicalRegion (x : ℝ) :
    forwardScattering c m n (x + π * Complex.I) ∈
      map ofReal '' physicalRegion c ![m, n, m, n] 0 3 := by
  obtain ⟨K, hK, he⟩ := forwardScattering_mem_image_physicalRegion c hm hn x
  rw [forwardScattering_add_pi_mul_I, ← he]
  refine ⟨Equiv.swap (1 : Fin 4) 3 • K, ?_, map_perm_smul _ _ _⟩
  rw [swap_smul_mem_physicalRegion_iff (by decide) (by decide)]
  have h : ![m, n, m, n] ∘ Equiv.swap (1 : Fin 4) 3 = ![m, n, m, n] := by
    funext i
    fin_cases i <;> rfl
  rwa [h]

/-!

## C. Mandelstam invariants in the strip

-/

variable (m n)

/-- The s invariant in forward scattering is affine in the hyperbolic cosine
of the relative rapidity. -/
lemma mandelstam_forwardScattering_zero_one :
    (forwardScattering c m n z).mandelstam 0 1 =
      ↑((m * c.val) ^ 2) + 2 * (↑(m * c.val) * ↑(n * c.val) * Complex.cosh z) +
        ↑((n * c.val) ^ 2) := by
  rw [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply,
    minkowskiProduct_add_add_self, forwardScattering_momentum]
  simp [minkowskiProduct_rapidityMomentum, sq]

/-- The momentum transfer vanishes throughout the forward scattering family. -/
lemma mandelstam_forwardScattering_zero_two :
    (forwardScattering c m n z).mandelstam 0 2 = 0 := by
  simp [mandelstam_eq_minkowskiForm, forwardScattering_momentum]

/-- The u invariant in forward scattering is the s invariant at a relative
rapidity shifted by an imaginary half period. -/
lemma mandelstam_forwardScattering_zero_three :
    (forwardScattering c m n z).mandelstam 0 3 =
      (forwardScattering c m n (z + π * Complex.I)).mandelstam 0 1 := by
  rw [forwardScattering_add_pi_mul_I, mandelstam_eq_minkowskiForm,
    mandelstam_eq_minkowskiForm, perm_smul_momentum, perm_smul_momentum]
  rfl

lemma mandelstam_forwardScattering_zero_one_im (x y : ℝ) :
    ((forwardScattering c m n (x + y * Complex.I)).mandelstam 0 1).im =
      2 * (m * c.val * (n * c.val) * (Real.sinh x * Real.sin y)) := by
  rw [mandelstam_forwardScattering_zero_one, Complex.cosh_add, Complex.cosh_mul_I,
    Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero]

variable {m n}

include hm hn in
/-- For positive masses and positive real part of relative rapidity the forward s
invariant lies in the upper half-plane inside the rapidity strip. -/
lemma mandelstam_forwardScattering_zero_one_im_pos {x y : ℝ} (hx : 0 < x) (hy : y ∈ Set.Ioo 0 π) :
    0 < ((forwardScattering c m n (x + y * Complex.I)).mandelstam 0 1).im := by
  rw [mandelstam_forwardScattering_zero_one_im]
  have := c.pos
  have hs := Real.sinh_pos_iff.mpr hx
  have ht := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  positivity

include hm hn in
/-- For positive masses and positive real part of relative rapidity the forward u
invariant lies in the lower half-plane inside the rapidity strip. -/
lemma mandelstam_forwardScattering_zero_three_im_neg {x y : ℝ} (hx : 0 < x) (hy : y ∈ Set.Ioo 0 π) :
    ((forwardScattering c m n (x + y * Complex.I)).mandelstam 0 3).im < 0 := by
  have h := mandelstam_forwardScattering_zero_one_im_pos c hm hn hx hy
  rw [mandelstam_forwardScattering_zero_three, mandelstam_forwardScattering_zero_one,
    Complex.cosh_add_pi_mul_I]
  rw [mandelstam_forwardScattering_zero_one] at h
  simpa only [mul_neg, Complex.add_im, Complex.ofReal_im, Complex.neg_im, zero_add,
    add_zero, neg_neg, neg_lt_zero] using h

end

end TwoToTwoKinematics
