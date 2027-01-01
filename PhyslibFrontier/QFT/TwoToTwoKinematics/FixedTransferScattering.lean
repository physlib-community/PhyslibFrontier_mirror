/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.Cosh
public import PhyslibFrontier.QFT.TwoToTwoKinematics.ForwardScattering
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Topology
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.TransverseRapidityMomentum
/-!

# Elastic scattering at fixed spacelike transfer

## i. Overview

Choose opposite transverse momenta for the incoming particles and reverse both
transverse components in the outgoing state. The longitudinal rapidities are unchanged
in the collision. Varying their difference through an imaginary half period exchanges
the second and fourth legs while keeping the transfer invariant fixed.

The total incoming momentum agrees with that of forward scattering at the transverse
masses. This relates the two rapidity strips without identifying their amplitudes.
No analyticity of scattering amplitudes is assumed or proved here.

## ii. Key results

- `TwoToTwoKinematics.isOnShell_fixedTransferScattering` holds at every complex rapidity.
- `TwoToTwoKinematics.fixedTransferScattering_add_pi_mul_I` exchanges the second pair.
- `TwoToTwoKinematics.mandelstam_fixedTransferScattering_zero_one_im_pos` locates the s invariant.

## iii. Table of contents

- A. Complex on-shell family
- B. Physical edges
- C. Mandelstam invariants in the strip

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I.B, the continuation in the upper
  half-plane of `s` at fixed negative `t`.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section IV.A.1, a path through complex
  four-momenta along which the Mandelstam variable `s` has positive imaginary part.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]
* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  analytic continuation of the amplitudes of the three processes.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]

-/

@[expose] public section

namespace TwoToTwoKinematics

noncomputable section

open Lorentz Lorentz.ComplexVector HasMinkowskiProduct
open scoped Real Pointwise

/-!

## A. Complex on-shell family

-/

/-- Elastic scattering of masses `m` and `n` at relative longitudinal rapidity `z`.
The incoming transverse momenta are plus and minus `q * c.val`, with light speed `c`.
The first particle has zero longitudinal momentum. -/
def fixedTransferScattering (c : SpeedOfLight) (m n q : ℝ) (z : ℂ) :
    TwoToTwoKinematics ComplexVector :=
  ofIncomingOutgoing (transverseRapidityMomentum c m q 0) (transverseRapidityMomentum c n (-q) z)
    (transverseRapidityMomentum c m (-q) 0) (transverseRapidityMomentum c n q z) (by
      rw [transverseRapidityMomentum_add_neg,
        _root_.add_comm (transverseRapidityMomentum c m (-q) 0),
        transverseRapidityMomentum_add_neg, _root_.add_comm])

variable (c : SpeedOfLight) (m n q : ℝ) (z : ℂ)

lemma fixedTransferScattering_momentum : (fixedTransferScattering c m n q z).momentum =
    ![transverseRapidityMomentum c m q 0, transverseRapidityMomentum c n (-q) z,
      -transverseRapidityMomentum c m (-q) 0, -transverseRapidityMomentum c n q z] := rfl

/-- At zero transfer the elastic family reduces to forward scattering. -/
lemma fixedTransferScattering_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    fixedTransferScattering c m n 0 z = forwardScattering c m n z := by
  apply TwoToTwoKinematics.ext
  simp [fixedTransferScattering_momentum, forwardScattering_momentum,
    transverseRapidityMomentum_zero c _ hm, transverseRapidityMomentum_zero c _ hn]

/-- All four external momenta stay on shell for complex relative rapidity. -/
lemma isOnShell_fixedTransferScattering :
    (fixedTransferScattering c m n q z).IsOnShell c ![m, n, m, n] := by
  rw [isOnShell_iff_complexVector_minkowskiProduct]
  intro i
  fin_cases i <;> simp [fixedTransferScattering_momentum]

/-- Each external momentum component at fixed transfer is entire in relative rapidity. -/
lemma differentiable_fixedTransferScattering_momentum (i : Fin 4) (μ : Fin 1 ⊕ Fin 3) :
    Differentiable ℂ fun z => ((fixedTransferScattering c m n q z).momentum i).val μ := by
  fin_cases i <;> simp [fixedTransferScattering_momentum, neg_val_apply,
    differentiable_transverseRapidityMomentum_val]

/-- The fixed-transfer kinematics depend continuously on complex relative rapidity. -/
lemma continuous_fixedTransferScattering : Continuous (fixedTransferScattering c m n q) :=
  continuous_iff_momentum.mpr fun i => continuous_iff_val.mpr fun μ =>
    (differentiable_fixedTransferScattering_momentum c m n q i μ).continuous

lemma continuous_fixedTransferScattering_ofReal_add_mul_I :
    Continuous fun p : ℝ × ℝ => fixedTransferScattering c m n q (p.1 + p.2 * Complex.I) :=
  (continuous_fixedTransferScattering c m n q).comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

/-- An imaginary half period in longitudinal rapidity exchanges the two legs of
the second particle at fixed transfer. -/
lemma fixedTransferScattering_add_pi_mul_I :
    fixedTransferScattering c m n q (z + π * Complex.I) =
      Equiv.swap (1 : Fin 4) 3 • fixedTransferScattering c m n q z := by
  apply TwoToTwoKinematics.ext
  funext i
  rw [perm_smul_momentum, fixedTransferScattering_momentum, fixedTransferScattering_momentum,
    transverseRapidityMomentum_add_pi_mul_I, transverseRapidityMomentum_add_pi_mul_I]
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-!

## B. Physical edges

-/

variable {m n} (hm : 0 < m) (hn : 0 < n)

include hm hn in
/-- Real relative rapidity puts fixed-transfer scattering of massive particles in the s-channel. -/
lemma fixedTransferScattering_mem_image_physicalRegion (x : ℝ) :
    fixedTransferScattering c m n q x ∈ map ofReal '' physicalRegion c ![m, n, m, n] 0 1 := by
  have hp := realPart_transverseRapidityMomentum_mem_massShell q c hm 0
  rw [Complex.ofReal_zero] at hp
  have hq := realPart_transverseRapidityMomentum_mem_massShell (-q) c hn x
  have hr := realPart_transverseRapidityMomentum_mem_massShell (-q) c hm 0
  rw [Complex.ofReal_zero] at hr
  have hs := realPart_transverseRapidityMomentum_mem_massShell q c hn x
  refine ⟨(fixedTransferScattering c m n q x).map realPart, ⟨hp, hq, ?_⟩, ?_⟩
  · intro i hi hj
    fin_cases i <;> simp_all [map_momentum, fixedTransferScattering_momentum, Set.mem_neg]
  · have h := ofReal_realPart_transverseRapidityMomentum m q c 0
    have h' := ofReal_realPart_transverseRapidityMomentum m (-q) c 0
    rw [Complex.ofReal_zero] at h h'
    apply TwoToTwoKinematics.ext
    funext i
    fin_cases i <;> simp [map_momentum, fixedTransferScattering_momentum, h, h']

include hm hn in
/-- The upper edge of the rapidity strip gives physical u-channel fixed-transfer scattering
for positive masses. -/
lemma fixedTransferScattering_add_pi_mul_I_mem_image_physicalRegion (x : ℝ) :
    fixedTransferScattering c m n q (x + π * Complex.I) ∈
      map ofReal '' physicalRegion c ![m, n, m, n] 0 3 := by
  obtain ⟨K, hK, he⟩ := fixedTransferScattering_mem_image_physicalRegion c q hm hn x
  rw [fixedTransferScattering_add_pi_mul_I, ← he]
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

/-- The s invariant equals the forward scattering invariant at the transverse masses. -/
lemma mandelstam_fixedTransferScattering_zero_one :
    (fixedTransferScattering c m n q z).mandelstam 0 1 =
      (forwardScattering c (transverseMass m q) (transverseMass n q) z).mandelstam 0 1 := by
  simp [mandelstam_eq_minkowskiForm, fixedTransferScattering_momentum,
    forwardScattering_momentum, transverseRapidityMomentum_add_neg]

/-- The s invariant in elastic scattering is affine in the hyperbolic cosine of
relative rapidity at fixed transfer. -/
lemma mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh :
    (fixedTransferScattering c m n q z).mandelstam 0 1 =
      ↑((transverseMass m q * c.val) ^ 2 + (transverseMass n q * c.val) ^ 2) +
      ↑(2 * (transverseMass m q * c.val) * (transverseMass n q * c.val)) * Complex.cosh z := by
  rw [mandelstam_fixedTransferScattering_zero_one, mandelstam_forwardScattering_zero_one]
  push_cast
  ring

section

variable {m n z}

include hm hn in
/-- At fixed transfer the distance in the s plane to the zero-rapidity endpoint
is proportional to the difference of the hyperbolic cosine of the real rapidity
and the cosine of the imaginary rapidity. -/
lemma norm_mandelstam_fixedTransferScattering_sub_mandelstam_fixedTransferScattering_zero (z : ℂ) :
    ‖(fixedTransferScattering c m n q z).mandelstam 0 1 -
      (fixedTransferScattering c m n q 0).mandelstam 0 1‖ =
      2 * (transverseMass m q * c.val) * (transverseMass n q * c.val) *
        (Real.cosh z.re - Real.cos z.im) := by
  rw [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh,
    mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh, Complex.cosh_zero,
    add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (two_mul_transverseMass_mul_transverseMass_pos c q hm hn).le]
  rw [Complex.norm_cosh_sub_one]

include hm hn in
/-- At fixed transfer the distance in the s plane to the crossed endpoint at
imaginary rapidity π is proportional to the sum of the hyperbolic cosine of the
real rapidity and the cosine of the imaginary rapidity. -/
lemma norm_mandelstam_fixedTransferScattering_sub_mandelstam_fixedTransferScattering_pi_mul_I
    (z : ℂ) :
    ‖(fixedTransferScattering c m n q z).mandelstam 0 1 -
      (fixedTransferScattering c m n q (π * Complex.I)).mandelstam 0 1‖ =
      2 * (transverseMass m q * c.val) * (transverseMass n q * c.val) *
        (Real.cosh z.re + Real.cos z.im) := by
  have hp : Complex.cosh (π * Complex.I) = -1 := by
    rw [Complex.cosh_mul_I, Complex.cos_pi]
  rw [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh,
    mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh, hp,
    add_sub_add_left_eq_sub, ← mul_sub, sub_neg_eq_add, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (two_mul_transverseMass_mul_transverseMass_pos c q hm hn).le]
  rw [Complex.norm_cosh_add_one]

lemma hasStrictDerivAt_mandelstam_fixedTransferScattering_zero_one (w : ℂ) :
    HasStrictDerivAt (fun v => (fixedTransferScattering c m n q v).mandelstam 0 1)
      (↑(2 * (transverseMass m q * c.val) * (transverseMass n q * c.val)) * Complex.sinh w) w := by
  simp only [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh]
  exact ((Complex.hasStrictDerivAt_cosh w).const_mul _).const_add _

include hm hn in
lemma deriv_mandelstam_fixedTransferScattering_zero_one_ne_zero (hz : 0 < z.re) :
    deriv (fun v => (fixedTransferScattering c m n q v).mandelstam 0 1) z ≠ 0 := by
  rw [(hasStrictDerivAt_mandelstam_fixedTransferScattering_zero_one c q z).hasDerivAt.deriv]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (two_mul_transverseMass_mul_transverseMass_pos c q hm hn).ne') ?_
  intro he
  have h : Complex.exp z = Complex.exp (-z) := by
    apply sub_eq_zero.mp
    simpa [Complex.sinh] using he
  have h' := congrArg norm h
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, Complex.neg_re] at h'
  linarith

end

/-- In elastic scattering with reversed transverse momenta, the transfer invariant
is minus the square of twice the incoming transverse momentum. -/
lemma mandelstam_fixedTransferScattering_zero_two :
    (fixedTransferScattering c m n q z).mandelstam 0 2 = -(2 * ↑(q * c.val)) ^ 2 := by
  simp [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply,
    fixedTransferScattering_momentum, ← sub_eq_add_neg, transverseRapidityMomentum_sub_neg,
    minkowskiProduct_eq_val, Fin.sum_univ_three, sq]

/-- The u invariant in fixed-transfer scattering is the s invariant at a relative
rapidity shifted by an imaginary half period. -/
lemma mandelstam_fixedTransferScattering_zero_three :
    (fixedTransferScattering c m n q z).mandelstam 0 3 =
      (fixedTransferScattering c m n q (z + π * Complex.I)).mandelstam 0 1 := by
  rw [fixedTransferScattering_add_pi_mul_I, mandelstam_eq_minkowskiForm,
    mandelstam_eq_minkowskiForm, perm_smul_momentum, perm_smul_momentum]
  rfl

variable {m n}

include hm hn in
/-- For positive masses and positive real part of relative rapidity the s
invariant lies in the upper half-plane inside the rapidity strip. -/
lemma mandelstam_fixedTransferScattering_zero_one_im_pos {x y : ℝ}
    (hx : 0 < x) (hy : y ∈ Set.Ioo 0 π) :
    0 < ((fixedTransferScattering c m n q (x + y * Complex.I)).mandelstam 0 1).im := by
  rw [mandelstam_fixedTransferScattering_zero_one]
  exact mandelstam_forwardScattering_zero_one_im_pos c (transverseMass_pos q hm)
    (transverseMass_pos q hn) hx hy

include hm hn in
/-- For positive masses and positive real part of relative rapidity the u
invariant lies in the lower half-plane inside the rapidity strip. -/
lemma mandelstam_fixedTransferScattering_zero_three_im_neg {x y : ℝ}
    (hx : 0 < x) (hy : y ∈ Set.Ioo 0 π) :
    ((fixedTransferScattering c m n q (x + y * Complex.I)).mandelstam 0 3).im < 0 := by
  rw [mandelstam_fixedTransferScattering_zero_three, mandelstam_fixedTransferScattering_zero_one,
    ← mandelstam_forwardScattering_zero_three]
  exact mandelstam_forwardScattering_zero_three_im_neg c (transverseMass_pos q hm)
    (transverseMass_pos q hn) hx hy

include hm hn in
/-- For positive masses the s invariant at fixed transfer maps relative rapidities with
positive real part and imaginary part strictly between zero and π bijectively onto the
upper half-plane. -/
lemma bijOn_mandelstam_fixedTransferScattering_zero_one :
    Set.BijOn (fun w => (fixedTransferScattering c m n q w).mandelstam 0 1)
      {w | 0 < w.re ∧ w.im ∈ Set.Ioo 0 π} {v | 0 < v.im} := by
  let a := (transverseMass m q * c.val) ^ 2 + (transverseMass n q * c.val) ^ 2
  let b := 2 * (transverseMass m q * c.val) * (transverseMass n q * c.val)
  have hb : 0 < b := two_mul_transverseMass_mul_transverseMass_pos c q hm hn
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simpa only [Set.mem_ofPred_eq, Complex.re_add_im] using
      mandelstam_fixedTransferScattering_zero_one_im_pos c q hm hn hw.1 hw.2
  · intro z hz w hw he
    simp only [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh,
      add_right_inj] at he
    exact Complex.injOn_cosh hz hw (mul_left_cancel₀ hb' he)
  · intro s hs
    have hp : 0 < ((s - a) / (b : ℂ)).im := by
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hs hb
    obtain ⟨z, hz, he⟩ := Complex.bijOn_cosh.surjOn hp
    refine ⟨z, hz, ?_⟩
    dsimp only
    rw [mandelstam_fixedTransferScattering_zero_one_eq_add_mul_cosh, he,
      mul_div_cancel₀ _ hb', add_sub_cancel]

end

end TwoToTwoKinematics
