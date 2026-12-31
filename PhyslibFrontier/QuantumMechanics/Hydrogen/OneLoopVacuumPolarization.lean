/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingVacuumPolarizationCorrection
/-!

# One-loop vacuum polarization in hydrogen

## i. Overview

For a fixed point proton we take the renormalized electron loop in Feynman parameter
form as input. We use the sign convention in which the fractional increase in the
magnitude of the Coulomb potential is positive (minus the Euclidean polarization
in de Rafael's convention). The argument is the momentum transfer in units of twice
the electron mass times the speed of light.

The Fourier convention here gives the Coulomb potential as `-4 π k / q²` at wave
number `q`, where `k` is the Coulomb coupling. A constant in this representation
corresponds to a delta potential of the same strength. We derive the constant by
taking the low wave number limit, not by integrating against a bound state.
The bounds on the momentum kernel are not error bounds on the energy shift.

## ii. Key results

- `HydrogenAtom.oneLoopVacuumPolarization_mem_Icc` : finite momentum bounds.
- `HydrogenAtom.tendsto_oneLoopVacuumPolarization_div_sq` : the low momentum coefficient.
- `HydrogenAtom.tendsto_mul_oneLoopVacuumPolarization_mul_contactDensity` :
  recovery of the leading vacuum polarization shift.
- `HydrogenAtom.mul_oneLoopVacuumPolarization_sub_mem_Icc` : bounds on the contact error.
- `HydrogenAtom.tendsto_mul_oneLoopVacuumPolarization_sub_div_sq` : the quadratic coefficient
  of the momentum-space potential.

## iii. Table of contents

- A. Renormalized electron loop
- B. Low momentum behavior
- C. Contact interaction
- D. First correction to the contact approximation

## iv. References

* E. de Rafael, Hadronic Vacuum Polarization in QCD and its Evaluation in the Euclidean,
  equation (4.3), <https://arxiv.org/pdf/1702.06783#page=9>. [ref: de_rafael_2017]
* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (31)–(32), <https://arxiv.org/pdf/hep-ph/0002158#page=23>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Constants Real Filter Topology

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. Renormalized electron loop
-/

/-- The one-loop fractional correction to the momentum-space Coulomb potential
at momentum transfer `2 m c t`, with electron mass `m` and speed of light `c`.
The real variable `t` may have either sign. -/
def oneLoopVacuumPolarization (t : ℝ) : ℝ :=
  H.fineStructureConstant c / (2 * π) *
    ∫ y : ℝ in 0..1, (1 - y ^ 2) * log (1 + t ^ 2 * (1 - y ^ 2))

/-- The fractional vacuum polarization correction to the Coulomb potential vanishes
at zero momentum transfer. -/
@[simp] lemma oneLoopVacuumPolarization_zero : H.oneLoopVacuumPolarization c 0 = 0 := by
  simp [oneLoopVacuumPolarization]

/-- Reversal of momentum transfer leaves the fractional vacuum polarization correction
to the Coulomb potential unchanged. -/
@[simp] lemma oneLoopVacuumPolarization_neg (t : ℝ) :
    H.oneLoopVacuumPolarization c (-t) = H.oneLoopVacuumPolarization c t := by
  simp only [oneLoopVacuumPolarization, neg_sq]

private lemma oneLoopVacuumPolarization_eq_and_continuousOn (t : ℝ) :
    let f := fun y : ℝ => (1 - y ^ 2) * log (1 + t ^ 2 * (1 - y ^ 2))
    H.oneLoopVacuumPolarization c t = H.fineStructureConstant c / (2 * π) *
      (∫ y in (0 : ℝ)..1, f y) ∧ ContinuousOn f (Set.uIcc 0 1) := by
  refine ⟨rfl, ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) ?_)⟩
  rw [Set.uIcc_of_le zero_le_one]
  intro y hy
  have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  positivity

/-- For attraction the fractional vacuum polarization correction to the Coulomb
potential increases strictly with the magnitude of the momentum transfer. -/
lemma oneLoopVacuumPolarization_strictMonoOn (hk : 0 < H.k) :
    StrictMonoOn (H.oneLoopVacuumPolarization c) (Set.Ici 0) := by
  intro s hs t _ hst
  obtain ⟨es, cs⟩ := H.oneLoopVacuumPolarization_eq_and_continuousOn c s
  obtain ⟨et, ct⟩ := H.oneLoopVacuumPolarization_eq_and_continuousOn c t
  rw [es, et]
  apply mul_lt_mul_of_pos_left _ (div_pos (H.fineStructureConstant_pos c hk) (by positivity))
  have hsq := pow_lt_pow_left₀ hst (Set.mem_Ici.mp hs) (by decide : 2 ≠ 0)
  rw [Set.uIcc_of_le zero_le_one] at cs ct
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one cs ct ?_ ?_
  · intro y hy
    have hw : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hsq.le hw) _)) hw
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, mul_one, one_mul]
    exact log_lt_log (by positivity) (by linarith)

/-!
## B. Low momentum behavior
-/

private lemma oneLoopVacuumPolarization_quadratic_moment (a : ℝ) :
    H.fineStructureConstant c / (2 * π) * (∫ y : ℝ in 0..1, a * (1 - y ^ 2) ^ 2) =
      4 * H.fineStructureConstant c / (15 * π) * a := by
  have hq : (∫ y : ℝ in 0..1, a * (1 - y ^ 2) ^ 2) = a * (8 / 15) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h : (fun y : ℝ => (1 - y ^ 2) ^ 2) = fun y => 1 - 2 * y ^ 2 + y ^ 4 := by
      ext; ring
    rw [h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hq]
  ring

/-- For attraction the fractional vacuum polarization correction to the Coulomb potential
lies between its quadratic approximation divided by `1 + t ^ 2` and the approximation itself,
where `t` is the momentum transfer in units of twice the electron mass times the speed of light. -/
lemma oneLoopVacuumPolarization_mem_Icc (hk : 0 < H.k) (t : ℝ) :
    H.oneLoopVacuumPolarization c t ∈ Set.Icc
      (4 * H.fineStructureConstant c / (15 * π) * t ^ 2 / (1 + t ^ 2))
      (4 * H.fineStructureConstant c / (15 * π) * t ^ 2) := by
  obtain ⟨e, cf⟩ := H.oneLoopVacuumPolarization_eq_and_continuousOn c t
  have hi (a : ℝ) : IntervalIntegrable (fun y : ℝ => a * (1 - y ^ 2) ^ 2)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hp := div_pos (H.fineStructureConstant_pos c hk) (by positivity : 0 < 2 * π)
  rw [e]
  constructor
  · have hl := intervalIntegral.integral_mono_on zero_le_one
      (hi (t ^ 2 / (1 + t ^ 2))) cf.intervalIntegrable (by
        intro y hy
        have hw : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        set z := t ^ 2 * (1 - y ^ 2)
        have hz : 0 ≤ z := by positivity
        have hz' : z ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg y])
        have hlog := log_le_sub_one_of_pos (show 0 < (1 + z)⁻¹ by positivity)
        rw [log_inv] at hlog
        calc
          _ = (1 - y ^ 2) * (z / (1 + t ^ 2)) := by dsimp [z]; ring
          _ ≤ (1 - y ^ 2) * (z / (1 + z)) := by
            gcongr
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hw
            rw [show z / (1 + z) = 1 - (1 + z)⁻¹ by field_simp; ring]
            linarith)
    have h := mul_le_mul_of_nonneg_left hl hp.le
    rw [H.oneLoopVacuumPolarization_quadratic_moment c] at h
    exact le_trans (le_of_eq (by ring)) h
  · have hu := intervalIntegral.integral_mono_on zero_le_one cf.intervalIntegrable
      (hi (t ^ 2)) (by
        intro y hy
        have hw : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hlog := log_le_sub_one_of_pos (show 0 < 1 + t ^ 2 * (1 - y ^ 2) by positivity)
        exact (mul_le_mul_of_nonneg_left hlog hw).trans_eq (by ring))
    have h := mul_le_mul_of_nonneg_left hu hp.le
    rw [H.oneLoopVacuumPolarization_quadratic_moment c] at h
    exact h

/-- The fractional vacuum polarization correction is positive for nonzero momentum
transfer in an attractive Coulomb field. -/
lemma oneLoopVacuumPolarization_pos (hk : 0 < H.k) {t : ℝ} (ht : t ≠ 0) :
    0 < H.oneLoopVacuumPolarization c t := by
  have ha := H.fineStructureConstant_pos c hk
  exact lt_of_lt_of_le (by positivity) (H.oneLoopVacuumPolarization_mem_Icc c hk t).1

/-- As the wave number tends to zero, the ratio of the fractional vacuum polarization
correction to the Coulomb potential to the squared wave number approaches a constant
for any fixed proportionality between momentum transfer and wave number. -/
lemma tendsto_oneLoopVacuumPolarization_div_sq (hk : 0 < H.k) (a : ℝ) :
    Tendsto (fun q : ℝ => H.oneLoopVacuumPolarization c (a * q) / q ^ 2) (𝓝[≠] 0)
      (𝓝 (4 * H.fineStructureConstant c / (15 * π) * a ^ 2)) := by
  let b := 4 * H.fineStructureConstant c / (15 * π)
  have hl : Tendsto (fun q : ℝ => b * a ^ 2 / (1 + (a * q) ^ 2)) (𝓝[≠] 0)
      (𝓝 (b * a ^ 2)) := by
    simpa using (show ContinuousAt (fun q : ℝ => b * a ^ 2 / (1 + (a * q) ^ 2)) 0 by
      fun_prop (disch := positivity)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hn : q ≠ 0 := hq
    apply (le_div_iff₀ (sq_pos_of_ne_zero hn)).2
    exact le_trans (le_of_eq (by dsimp [b]; ring))
      (H.oneLoopVacuumPolarization_mem_Icc c hk (a * q)).1
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hn : q ≠ 0 := hq
    apply (div_le_iff₀ (sq_pos_of_ne_zero hn)).2
    exact (H.oneLoopVacuumPolarization_mem_Icc c hk (a * q)).2.trans_eq (by ring)

/-!
## C. Contact interaction
-/

/-- At nonzero wave number the momentum-space vacuum polarization potential lies between
its negative contact coefficient and that coefficient divided by one plus the square of
the wave number measured in units of twice the electron mass times the speed of light
divided by the reduced Planck constant. -/
lemma mul_oneLoopVacuumPolarization_mem_Icc (hk : 0 < H.k) {q : ℝ} (hq : q ≠ 0) :
    let a := (ℏ : ℝ) / (H.m * c) / 2
    let v := -4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2
    (-4) * π * H.k / q ^ 2 * H.oneLoopVacuumPolarization c (a * q) ∈
      Set.Icc v (v / (1 + (a * q) ^ 2)) := by
  intro a v
  have hp := pi_pos
  have hneg : -4 * π * H.k / q ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
  obtain ⟨hl, hu⟩ := H.oneLoopVacuumPolarization_mem_Icc c hk (a * q)
  have e : -4 * π * H.k / q ^ 2 *
      (4 * H.fineStructureConstant c / (15 * π) * (a * q) ^ 2) = v := by
    dsimp [a, v]
    field_simp
    ring
  constructor
  · exact e.ge.trans (mul_le_mul_of_nonpos_left hu hneg)
  · exact (mul_le_mul_of_nonpos_left hl hneg).trans_eq (by rw [← mul_div_assoc, e])

/-- The low wave number limit of the vacuum polarization potential gives the
strength of the attractive contact interaction. -/
lemma tendsto_mul_oneLoopVacuumPolarization (hk : 0 < H.k) :
    Tendsto (fun q : ℝ => -4 * π * H.k / q ^ 2 *
      H.oneLoopVacuumPolarization c ((ℏ : ℝ) / (H.m * c) / 2 * q)) (𝓝[≠] 0)
      (𝓝 (-4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2)) := by
  have h := (H.tendsto_oneLoopVacuumPolarization_div_sq c hk
    ((ℏ : ℝ) / (H.m * c) / 2)).const_mul (-4 * π * H.k)
  have hp := pi_pos
  convert h using 2
  · ring
  · field_simp
    ring

/-- As the wave number tends to zero, the momentum-space vacuum polarization potential
times the probability density at the nucleus approaches the leading vacuum polarization
energy shift. -/
lemma tendsto_mul_oneLoopVacuumPolarization_mul_contactDensity (hk : 0 < H.k)
    (nᵣ : ℕ) (κ : ℤ) :
    Tendsto (fun q : ℝ => -4 * π * H.k / q ^ 2 *
      H.oneLoopVacuumPolarization c ((ℏ : ℝ) / (H.m * c) / 2 * q) * H.contactDensity nᵣ κ)
      (𝓝[≠] 0) (𝓝 (H.leadingVacuumPolarizationCorrection c nᵣ κ)) := by
  exact (H.tendsto_mul_oneLoopVacuumPolarization c hk).mul_const (H.contactDensity nᵣ κ)

/-!
## D. First correction to the contact approximation
-/

private lemma oneLoopVacuumPolarization_sub_eq_integral (t : ℝ) :
    let f := fun y : ℝ => t ^ 2 * (1 - y ^ 2) ^ 2 -
      (1 - y ^ 2) * log (1 + t ^ 2 * (1 - y ^ 2))
    4 * H.fineStructureConstant c / (15 * π) * t ^ 2 - H.oneLoopVacuumPolarization c t =
      H.fineStructureConstant c / (2 * π) * (∫ y in (0 : ℝ)..1, f y) ∧
      IntervalIntegrable f MeasureTheory.volume 0 1 := by
  obtain ⟨e, cf⟩ := H.oneLoopVacuumPolarization_eq_and_continuousOn c t
  have hi : IntervalIntegrable (fun y : ℝ => t ^ 2 * (1 - y ^ 2) ^ 2)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨?_, hi.sub cf.intervalIntegrable⟩
  dsimp only
  rw [e, intervalIntegral.integral_sub hi cf.intervalIntegrable, mul_sub,
    H.oneLoopVacuumPolarization_quadratic_moment c]

/-- For attraction the quadratic approximation overestimates the fractional vacuum polarization
correction to the Coulomb potential by an amount with matching leading quartic bounds. -/
lemma sub_oneLoopVacuumPolarization_mem_Icc (hk : 0 < H.k) (t : ℝ) :
    let b := 4 * H.fineStructureConstant c / (15 * π)
    let d := 4 * H.fineStructureConstant c / (35 * π)
    b * t ^ 2 - H.oneLoopVacuumPolarization c t ∈
      Set.Icc (d * t ^ 4 / (1 + t ^ 2)) (d * t ^ 4) := by
  intro b d
  have bounds {y : ℝ}
      (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      let w := 1 - y ^ 2
      t ^ 2 * w ^ 2 - w * log (1 + t ^ 2 * w) ∈
        Set.Icc (t ^ 4 / 2 / (1 + t ^ 2) * w ^ 3) (t ^ 4 / 2 * w ^ 3) := by
    intro w
    let z := t ^ 2 * w
    have hw : 0 ≤ w := by dsimp [w]; nlinarith [hy.1, hy.2]
    have hz : 0 ≤ z := by positivity
    have hzt : z ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
    have hi : IntervalIntegrable (fun x : ℝ => x / (1 + x)) MeasureTheory.volume 0 z := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      rw [Set.uIcc_of_le hz]
      exact fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hx.1)
    have he : (∫ x : ℝ in 0..z, x / (1 + x)) = z - log (1 + z) := by
      have hd : ∀ x ∈ Set.uIcc 0 z, HasDerivAt (fun r : ℝ => r - log (1 + r))
          (x / (1 + x)) x := by
        rw [Set.uIcc_of_le hz]
        intro x hx
        have hp := add_pos_of_pos_of_nonneg zero_lt_one hx.1
        convert (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hp.ne') using 1
        field_simp
        ring
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hx : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 z :=
      continuous_id.intervalIntegrable _ _
    have hl := intervalIntegral.integral_mono_on hz (hx.div_const (1 + t ^ 2)) hi (by
      intro x h
      exact div_le_div_of_nonneg_left h.1 (by linarith [h.1]) (by linarith [h.2]))
    have hu := intervalIntegral.integral_mono_on hz hi hx (by
      intro x h
      exact div_le_self h.1 (le_add_of_nonneg_right h.1))
    rw [he, intervalIntegral.integral_div, integral_id] at hl
    rw [he, integral_id] at hu
    constructor
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl hw).trans_eq ?_)
      · exact le_of_eq (by dsimp [z]; ring)
      · dsimp [z]; ring
    · exact le_trans (le_of_eq (by dsimp [z]; ring))
        ((mul_le_mul_of_nonneg_left hu hw).trans_eq (by dsimp [z]; ring))
  have cub (a : ℝ) : (∫ y : ℝ in 0..1, a * (1 - y ^ 2) ^ 3) = a * (16 / 35) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h : (fun y : ℝ => (1 - y ^ 2) ^ 3) =
        fun y => 1 - 3 * y ^ 2 + 3 * y ^ 4 - y ^ 6 := by ext; ring
    rw [h, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hi (a : ℝ) : IntervalIntegrable (fun y : ℝ => a * (1 - y ^ 2) ^ 3)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  obtain ⟨e, hf⟩ := H.oneLoopVacuumPolarization_sub_eq_integral c t
  have hp := div_pos (H.fineStructureConstant_pos c hk) (by positivity : 0 < 2 * π)
  dsimp [b, d]
  rw [e]
  constructor
  · have hl := intervalIntegral.integral_mono_on zero_le_one (hi (t ^ 4 / 2 / (1 + t ^ 2)))
      hf (fun _ hy => (bounds hy).1)
    rw [cub] at hl
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl hp.le)
  · have hu := intervalIntegral.integral_mono_on zero_le_one hf (hi (t ^ 4 / 2))
      (fun _ hy => (bounds hy).2)
    rw [cub] at hu
    exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by ring)

/-- The deficit of the fractional vacuum polarization correction relative to the quadratic
approximation has a definite quartic coefficient at low momentum. -/
lemma tendsto_sub_oneLoopVacuumPolarization_div_pow (hk : 0 < H.k) (a : ℝ) :
    let b := 4 * H.fineStructureConstant c / (15 * π)
    Tendsto (fun q : ℝ => (b * (a * q) ^ 2 - H.oneLoopVacuumPolarization c (a * q)) / q ^ 4)
      (𝓝[≠] 0) (𝓝 (4 * H.fineStructureConstant c / (35 * π) * a ^ 4)) := by
  intro b
  let d := 4 * H.fineStructureConstant c / (35 * π)
  have hl : Tendsto (fun q : ℝ => d * a ^ 4 / (1 + (a * q) ^ 2)) (𝓝[≠] 0)
      (𝓝 (d * a ^ 4)) := by
    simpa using (show ContinuousAt (fun q : ℝ => d * a ^ 4 / (1 + (a * q) ^ 2)) 0 by
      fun_prop (disch := positivity)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hn : q ≠ 0 := hq
    apply (le_div_iff₀ (by positivity : 0 < q ^ 4)).2
    exact le_trans (le_of_eq (by dsimp [d]; ring))
      (H.sub_oneLoopVacuumPolarization_mem_Icc c hk (a * q)).1
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hn : q ≠ 0 := hq
    apply (div_le_iff₀ (by positivity : 0 < q ^ 4)).2
    exact (H.sub_oneLoopVacuumPolarization_mem_Icc c hk (a * q)).2.trans_eq (by ring)

private lemma mul_oneLoopVacuumPolarization_sub_eq_mul_sub {q : ℝ} (hq : q ≠ 0) :
    let a := (ℏ : ℝ) / (H.m * c) / 2
    let v := -4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2
    let b := 4 * H.fineStructureConstant c / (15 * π)
    (-4) * π * H.k / q ^ 2 * H.oneLoopVacuumPolarization c (a * q) - v =
      4 * π * H.k / q ^ 2 * (b * (a * q) ^ 2 - H.oneLoopVacuumPolarization c (a * q)) := by
  intro a v b
  have hp := pi_pos
  have e : 4 * π * H.k / q ^ 2 * (b * (a * q) ^ 2) = -v := by
    dsimp [a, v, b]
    field_simp
    ring
  rw [mul_sub, e]
  ring

/-- At nonzero wave number the excess of the one-loop vacuum polarization potential
over its contact coefficient admits two-sided bounds with the same leading quadratic term. -/
lemma mul_oneLoopVacuumPolarization_sub_mem_Icc (hk : 0 < H.k) {q : ℝ} (hq : q ≠ 0) :
    let a := (ℏ : ℝ) / (H.m * c) / 2
    let v := -4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2
    let u := H.k * H.fineStructureConstant c / 35 * ((ℏ : ℝ) / (H.m * c)) ^ 4
    (-4) * π * H.k / q ^ 2 * H.oneLoopVacuumPolarization c (a * q) - v ∈
      Set.Icc (u * q ^ 2 / (1 + (a * q) ^ 2)) (u * q ^ 2) := by
  intro a v u
  rw [H.mul_oneLoopVacuumPolarization_sub_eq_mul_sub c hq]
  obtain ⟨hl, hu⟩ := H.sub_oneLoopVacuumPolarization_mem_Icc c hk (a * q)
  have hp := pi_pos
  have hm : 0 ≤ 4 * π * H.k / q ^ 2 := by positivity
  have e : 4 * π * H.k / q ^ 2 * (4 * H.fineStructureConstant c / (35 * π) * (a * q) ^ 4) =
      u * q ^ 2 := by
    dsimp [a, u]
    field_simp
    ring
  constructor
  · exact le_trans (le_of_eq (by rw [← mul_div_assoc, e])) (mul_le_mul_of_nonneg_left hl hm)
  · exact (mul_le_mul_of_nonneg_left hu hm).trans_eq e

/-- For positive Coulomb coupling the contact approximation overestimates the strength of
the attractive vacuum polarization potential at every nonzero wave number. -/
lemma lt_mul_oneLoopVacuumPolarization (hk : 0 < H.k) {q : ℝ} (hq : q ≠ 0) :
    -4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2 <
      -4 * π * H.k / q ^ 2 * H.oneLoopVacuumPolarization c ((ℏ : ℝ) / (H.m * c) / 2 * q) := by
  have ha := H.fineStructureConstant_pos c hk
  have hm := H.m_pos
  have hc := c.pos
  have hh := ℏ_pos
  exact sub_pos.mp (lt_of_lt_of_le (by positivity)
    (H.mul_oneLoopVacuumPolarization_sub_mem_Icc c hk hq).1)

/-- The first momentum-dependent correction to the vacuum polarization contact potential is
quadratic in wave number with a coefficient proportional to the fourth power of the
electron’s reduced Compton wavelength. -/
lemma tendsto_mul_oneLoopVacuumPolarization_sub_div_sq (hk : 0 < H.k) :
    let a := (ℏ : ℝ) / (H.m * c) / 2
    let v := -4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2
    Tendsto (fun q : ℝ => (-4 * π * H.k / q ^ 2 * H.oneLoopVacuumPolarization c (a * q) - v)
      / q ^ 2) (𝓝[≠] 0)
      (𝓝 (H.k * H.fineStructureConstant c / 35 * ((ℏ : ℝ) / (H.m * c)) ^ 4)) := by
  intro a v
  have h := (H.tendsto_sub_oneLoopVacuumPolarization_div_pow c hk a).const_mul (4 * π * H.k)
  have hp := pi_pos
  have e : 4 * π * H.k * (4 * H.fineStructureConstant c / (35 * π) * a ^ 4) =
      H.k * H.fineStructureConstant c / 35 * ((ℏ : ℝ) / (H.m * c)) ^ 4 := by
    dsimp [a]
    field_simp
    ring
  rw [← e]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [H.mul_oneLoopVacuumPolarization_sub_eq_mul_sub c (show q ≠ 0 from hq)]
  ring

end
end HydrogenAtom
end QuantumMechanics
