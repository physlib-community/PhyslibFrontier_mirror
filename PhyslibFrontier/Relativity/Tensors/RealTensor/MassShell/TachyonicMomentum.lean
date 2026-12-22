/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
public import Physlib.Relativity.SL2C.Cover
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Tachyonic
/-!

# The zero-energy tachyonic four-momentum

## i. Overview

A spacelike four-momentum has no rest frame, but it has a frame where its energy vanishes.
There it is purely spatial. The four-momentum `(0, …, m c, …, 0)`, with `m c` in the slot of a
spatial axis, is the standard momentum of the tachyonic orbit in Wigner's classification.
Its little group gives the representations of the Poincaré group with spacelike momentum.

In this module we define this four-momentum and show that it lies on the tachyonic mass shell.
A boost along its axis can give it any energy. In `3 + 1` dimensions, a boost along the z axis
followed by a rotation reaches every four-momentum on the shell. So for a positive mass parameter
the tachyonic mass shell is a single orbit of the restricted Lorentz group. Unlike the massive and
massless shells, it does not split into two orbits by the sign of the energy.
For a nonzero mass parameter, a restricted Lorentz transformation belongs to the little group
exactly when the matrix column along the momentum axis matches the corresponding column of the
identity matrix. The magnitude of the momentum does not matter.

## ii. Key results

- `Lorentz.Vector.tachyonicMomentum` : the zero-energy four-momentum with mass parameter `m` along
  an axis of space.
- `Lorentz.Vector.tachyonicMomentum_mem_tachyonicMassShell` : it lies on the tachyonic mass shell.
- `Lorentz.Vector.boostAxis_smul_tachyonicMomentum` : a boost along the axis gives it an energy.
- `Lorentz.Vector.tachyonicMassShell_eq_orbit_tachyonicMomentum` : in `3 + 1` dimensions and for a
  positive mass parameter, the tachyonic mass shell is the orbit of the four-momentum along the
  z axis under the restricted Lorentz group.
- `Lorentz.Vector.stabilizer_tachyonicMomentum` : the little group for a nonzero mass parameter
  is the stabilizer of the spatial basis vector.

## iii. Table of contents

- A. The zero-energy four-momentum
- B. Boosts along the axis
- C. The tachyonic momentum orbit
- D. The tachyonic little group

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ}

/-!

## A. The zero-energy four-momentum

-/

/-- The four-momentum `(0, …, m c, …, 0)` of zero energy, with mass parameter `m` and with
momentum `m c` along the axis `i` of space, where `c` is the speed of light. -/
noncomputable def tachyonicMomentum (c : SpeedOfLight) (m : ℝ) (i : Fin d) : Vector d :=
  (m * c.val) • basis (Sum.inr i)

/-- The zero-energy four-momentum points along the axis, with coefficient `m c`. -/
lemma tachyonicMomentum_eq_smul_basis (i : Fin d) :
    tachyonicMomentum c m i = (m * c.val) • basis (Sum.inr i) := rfl

/-- The zero-energy four-momentum has no energy. -/
@[simp]
lemma timeComponent_tachyonicMomentum (i : Fin d) :
    (tachyonicMomentum c m i).timeComponent = 0 := by
  rw [tachyonicMomentum_eq_smul_basis, timeComponent_smul, timeComponent_basis_sum_inr, mul_zero]

/-- The momentum of the zero-energy four-momentum is `m c` along its axis. -/
@[simp]
lemma spatialPart_tachyonicMomentum (i : Fin d) :
    (tachyonicMomentum c m i).spatialPart = (m * c.val) • EuclideanSpace.single i 1 := by
  rw [tachyonicMomentum_eq_smul_basis, spatialPart_smul, spatialPart_basis_inr]

/-- The zero-energy four-momentum lies on the tachyonic mass shell of its mass parameter. -/
lemma tachyonicMomentum_mem_tachyonicMassShell (i : Fin d) :
    tachyonicMomentum c m i ∈ tachyonicMassShell c m := by
  rw [mem_tachyonicMassShell_iff, minkowskiProduct_self_eq_sq_sub,
    timeComponent_tachyonicMomentum, spatialPart_tachyonicMomentum, norm_smul, PiLp.norm_single,
    norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  ring

open Dimension UnitDependent LTMCTUnitChoices

/-- The zero-energy four-momentum scales as mass times velocity under a change of units. -/
lemma tachyonicMomentum_isDimensionallyCorrect (i : Fin d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨tachyonicMomentum c m.val i⟩ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d))) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  apply WithDim.ext
  simp only [scaleUnit_apply_fun, WithDim.scaleUnit_val, tachyonicMomentum_eq_smul_basis,
    SpeedOfLight.scaleUnit_val, NNReal.smul_def, smul_eq_mul, smul_smul]
  rw [mul_mul_mul_comm, ← NNReal.coe_mul, ← map_mul, ← mul_assoc, ← NNReal.coe_mul,
    dimScale_mul_symm, NNReal.coe_one, one_mul]

/-!

## B. Boosts along the axis

-/

/-- Physlib's boost `LorentzGroup.boostAxis i t` along the axis `i`, with a real parameter
`t ≠ 0`, gives the zero-energy four-momentum the time component `-(m c) (t² - t⁻²) / 2`, so the
energy is `c` times this. Its momentum along the axis becomes `(m c) (t² + t⁻²) / 2`. For `t > 0`
the rapidity is `η = 2 log t`, so these are `-(m c) sinh η` and `(m c) cosh η`. -/
lemma boostAxis_smul_tachyonicMomentum (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    LorentzGroup.boostAxis i t ht • tachyonicMomentum c m i =
      (-(m * c.val * (t ^ 2 - t⁻¹ ^ 2) / 2)) • basis (Sum.inl 0) +
        (m * c.val * (t ^ 2 + t⁻¹ ^ 2) / 2) • basis (Sum.inr i) := by
  ext μ
  rw [smul_eq_sum, Fintype.sum_sum_type, apply_add, apply_smul, apply_smul, basis_apply,
    basis_apply]
  rcases μ with μ | j
  · simp [Fin.fin_one_eq_zero μ, LorentzGroup.boostAxis_apply, tachyonicMomentum_eq_smul_basis,
      basis_apply]
    ring
  · by_cases hj : j = i
    · subst hj
      simp [LorentzGroup.boostAxis_apply, tachyonicMomentum_eq_smul_basis, basis_apply]
      ring
    · simp [LorentzGroup.boostAxis_apply, tachyonicMomentum_eq_smul_basis, basis_apply, hj,
        Ne.symm hj]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The boosted zero-energy four-momentum still scales as mass times velocity under a change of
units. -/
lemma boostAxis_smul_tachyonicMomentum_isDimensionallyCorrect (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨LorentzGroup.boostAxis i t ht • tachyonicMomentum c m.val i⟩ :
        WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3))) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  apply WithDim.ext
  simp only [scaleUnit_apply_fun, WithDim.scaleUnit_val, tachyonicMomentum_eq_smul_basis]
  rw [← actionCLM_apply, ← actionCLM_apply, map_smul, map_smul, actionCLM_apply]
  simp only [SpeedOfLight.scaleUnit_val, NNReal.smul_def, smul_eq_mul, smul_smul]
  rw [mul_mul_mul_comm, ← NNReal.coe_mul, ← map_mul, ← mul_assoc, ← NNReal.coe_mul,
    dimScale_mul_symm, NNReal.coe_one, one_mul]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The explicit time component and momentum of the boosted zero-energy four-momentum scale as
mass times velocity under a change of units. -/
lemma boostAxis_smul_tachyonicMomentum_eq_isDimensionallyCorrect (i : Fin 3) (t : ℝ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨(-(m.val * c.val * (t ^ 2 - t⁻¹ ^ 2) / 2)) • basis (Sum.inl 0) +
        (m.val * c.val * (t ^ 2 + t⁻¹ ^ 2) / 2) • basis (Sum.inr i)⟩ :
        WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3))) := by
  by_cases ht : t = 0
  · subst ht
    rw [isDimensionallyCorrect_fun_iff]
    intro u v c
    funext m
    apply WithDim.ext
    simp [WithDim.scaleUnit_val]
  · simpa only [boostAxis_smul_tachyonicMomentum] using
      boostAxis_smul_tachyonicMomentum_isDimensionallyCorrect i t ht

/-!

## C. The tachyonic momentum orbit

-/

/-- In `3 + 1` dimensions and for a positive mass parameter, the tachyonic mass shell is the
orbit of the zero-energy four-momentum along the z axis (axis `2`) under the restricted Lorentz
group. A boost along the z axis sets the energy and a rotation sets the direction of motion. -/
lemma tachyonicMassShell_eq_orbit_tachyonicMomentum (hm : 0 < m) :
    (tachyonicMassShell c m : Set (Vector 3)) =
      MulAction.orbit (LorentzGroup.restricted 3) (tachyonicMomentum c m 2) := by
  ext p
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := LorentzGroup.exists_rotation_smul_eq p
    have hmc := mul_pos hm c.pos
    have hP : ‖p.spatialPart‖ ^ 2 = p.timeComponent ^ 2 + (m * c.val) ^ 2 := by
      rw [mem_tachyonicMassShell_iff, minkowskiProduct_self_eq_sq_sub] at hp
      linarith
    have hsum : 0 < ‖p.spatialPart‖ + p.timeComponent := by
      nlinarith [norm_nonneg p.spatialPart]
    set t := √(m * c.val / (‖p.spatialPart‖ + p.timeComponent))
    have ht2 : t ^ 2 = m * c.val / (‖p.spatialPart‖ + p.timeComponent) :=
      Real.sq_sqrt (div_pos hmc hsum).le
    have ht : t ≠ 0 := (Real.sqrt_pos.mpr (div_pos hmc hsum)).ne'
    have hB : LorentzGroup.boostAxis 2 t ht • (tachyonicMomentum c m 2 : Vector 3) =
        p.timeComponent • basis (Sum.inl 0) + ‖p.spatialPart‖ • basis (Sum.inr 2) := by
      rw [boostAxis_smul_tachyonicMomentum, inv_pow, ht2, inv_div]
      congr 2 <;> field_simp <;> nlinarith
    refine ⟨⟨R.1, LorentzGroup.rotations_subset_restricted 3 R.2⟩ *
      Lorentz.SL2C.toRestrictedLorentzGroup (Lorentz.SL2C.boostAxis 2 t ht), ?_⟩
    exact (mul_smul _ _ _).trans ((congrArg (R.1 • ·) hB).trans hR)
  · rintro ⟨Λ, rfl⟩
    exact (lorentzGroup_smul_mem_tachyonicMassShell_iff Λ.1).mpr
      (tachyonicMomentum_mem_tachyonicMassShell 2)

/-- Membership in the tachyonic momentum orbit, for a positive mass parameter, is independent of
units. -/
lemma mem_orbit_tachyonicMomentum_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      0 < m.val ∧ p.val ∈ MulAction.orbit (LorentzGroup.restricted 3)
        (tachyonicMomentum c m.val 2)) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  have h := NNReal.coe_pos.mpr (dimScale_pos v u M𝓭)
  apply propext
  rw [mul_pos_iff_of_pos_left h]
  refine and_congr_right fun hm => ?_
  rw [← tachyonicMassShell_eq_orbit_tachyonicMomentum (mul_pos h hm),
    ← tachyonicMassShell_eq_orbit_tachyonicMomentum hm]
  apply smul_mem_tachyonicMassShell_iff (NNReal.coe_pos.mpr (dimScale_pos v u _))
  rw [SpeedOfLight.scaleUnit_val, mul_mul_mul_comm _ m.val, ← NNReal.coe_mul, ← map_mul]

/-!

## D. The tachyonic little group

-/

open LorentzGroup

/-- For a nonzero mass parameter the restricted Lorentz transformations fixing the standard
spacelike momentum are exactly those fixing the corresponding spatial basis vector. -/
lemma stabilizer_tachyonicMomentum (hm : m ≠ 0) (c : SpeedOfLight) (i : Fin d) :
    MulAction.stabilizer (restricted d) (tachyonicMomentum c m i) =
      MulAction.stabilizer (restricted d) (basis (Sum.inr i)) := by
  ext Λ
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, tachyonicMomentum_eq_smul_basis,
    Subgroup.smul_def, ← actionCLM_apply, map_smul, actionCLM_apply,
    (smul_right_injective (Vector d) (mul_ne_zero hm c.pos.ne')).eq_iff, Subgroup.smul_def]

/-- For a nonzero mass parameter, membership in the tachyonic little group requires precisely
that the column along the momentum axis agree with the same column of the identity matrix. -/
lemma mem_stabilizer_tachyonicMomentum_iff (hm : m ≠ 0) (i : Fin d) (Λ : restricted d) :
    Λ ∈ MulAction.stabilizer (restricted d) (tachyonicMomentum c m i) ↔
      ∀ μ, Λ.1.1 μ (Sum.inr i) = if Sum.inr i = μ then 1 else 0 := by
  rw [stabilizer_tachyonicMomentum hm, mem_stabilizer_basis_iff]

/-- Changing mass and velocity units leaves the tachyonic little group unchanged, even in
the degenerate case where the momentum vanishes and the entire group fixes it. -/
lemma stabilizer_tachyonicMomentum_isDimensionallyCorrect (i : Fin d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      MulAction.stabilizer (restricted d) (tachyonicMomentum c m.val i)) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  rw [scaleUnit_apply_fun_left, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  by_cases hm : m.val = 0
  · simp [hm, tachyonicMomentum_eq_smul_basis]
  rw [stabilizer_tachyonicMomentum hm, stabilizer_tachyonicMomentum
    (mul_ne_zero (NNReal.coe_ne_zero.mpr (dimScale_pos v u M𝓭).ne') hm)]

/-- Changing mass and velocity units preserves the nonzero mass condition and the requirement
that the column along the momentum axis match the corresponding column of the identity matrix. -/
lemma mem_stabilizer_tachyonicMomentum_iff_isDimensionallyCorrect (i : Fin d)
    (Λ : restricted d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      m.val ≠ 0 ∧ (Λ ∈ MulAction.stabilizer (restricted d) (tachyonicMomentum c m.val i) ↔
        ∀ μ, Λ.1.1 μ (Sum.inr i) = if Sum.inr i = μ then 1 else 0)) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  rw [scaleUnit_apply_fun_left, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  apply propext
  have h := NNReal.coe_ne_zero.mpr (dimScale_pos v u M𝓭).ne'
  simp only [ne_eq, mul_eq_zero, h, false_or]
  by_cases hm : m.val = 0
  · simp [hm]
  rw [stabilizer_tachyonicMomentum hm, stabilizer_tachyonicMomentum (mul_ne_zero h hm)]

end Vector

end Lorentz
