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

## iii. Table of contents

- A. Renormalized electron loop
- B. Low momentum behavior
- C. Contact interaction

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

/-- For attraction the fractional vacuum polarization correction to the Coulomb potential
lies between its quadratic approximation divided by `1 + t ^ 2` and the approximation itself,
where `t` is the momentum transfer in units of twice the electron mass times the speed of light. -/
lemma oneLoopVacuumPolarization_mem_Icc (hk : 0 < H.k) (t : ℝ) :
    H.oneLoopVacuumPolarization c t ∈ Set.Icc
      (4 * H.fineStructureConstant c / (15 * π) * t ^ 2 / (1 + t ^ 2))
      (4 * H.fineStructureConstant c / (15 * π) * t ^ 2) := by
  obtain ⟨e, cf⟩ := H.oneLoopVacuumPolarization_eq_and_continuousOn c t
  have moment (a : ℝ) : (∫ y : ℝ in 0..1, a * (1 - y ^ 2) ^ 2) = a * (8 / 15) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h : (fun y : ℝ => (1 - y ^ 2) ^ 2) = fun y => 1 - 2 * y ^ 2 + y ^ 4 := by
      ext; ring
    rw [h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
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
    rw [moment] at hl
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl hp.le)
  · have hu := intervalIntegral.integral_mono_on zero_le_one cf.intervalIntegrable
      (hi (t ^ 2)) (by
        intro y hy
        have hw : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hlog := log_le_sub_one_of_pos (show 0 < 1 + t ^ 2 * (1 - y ^ 2) by positivity)
        exact (mul_le_mul_of_nonneg_left hlog hw).trans_eq (by ring))
    rw [moment] at hu
    exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by ring)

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

end
end HydrogenAtom
end QuantumMechanics
