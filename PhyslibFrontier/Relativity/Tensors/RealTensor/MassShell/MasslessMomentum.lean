/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
public import Physlib.Relativity.SL2C.CayleyKlein
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Basic
/-!

# The four-momentum of a massless particle along an axis

## i. Overview

A massless particle of energy `E` moving along an axis of space has four-momentum
`(E / c) (1, 0, …, 1, …, 0)`, with the `1` in the slot of that axis. This is the standard momentum
of the massless momentum orbit in Wigner's classification of the particles. The Lorentz
transformations that fix it form the little group of a massless particle.

In this module we define this four-momentum and show that, for a positive energy, it lies on the
massless mass shell. A boost along the direction of motion rescales its energy: this is the
relativistic Doppler shift. In `3 + 1` dimensions the spatial axes are indexed by `Fin 3`, and we
take the z axis to be axis `2 : Fin 3`, so its momentum is `masslessMomentum c E 2`. A rotation
turns the momentum along the z axis into a momentum in any direction, with the same energy.
Together, the rotations and the boosts along the z axis show that the massless mass shell is the
orbit of `masslessMomentum c E 2` under the restricted Lorentz group.
For `0 < E`, the orbit of `-masslessMomentum c E 2` is the past light cone without its tip.

With one dimension of space there are no rotations. There the massless mass shell splits into two
orbits, the particles moving left and right. The orbit is shown here in `3 + 1` dimensions. The
proof uses Physlib's rotations built from `SL(2, ℂ)`, which only exist in that case.

Finally, we study the little group of a massless momentum: the restricted Lorentz transformations
that fix it. For any nonzero energy this is the same group, the stabilizer of the null vector
with time component one and unit spatial part along the chosen axis.

## ii. Key results

- `Lorentz.Vector.masslessMomentum` : the four-momentum of a massless particle of energy `E` moving
  along an axis of space.
- `Lorentz.Vector.masslessMomentum_mem_massShell` : for a positive energy, it is on the massless
  mass shell.
- `Lorentz.Vector.boostAxis_smul_masslessMomentum` : the Doppler shift of the energy under a boost
  along the direction of motion.
- `Lorentz.Vector.exists_rotation_smul_masslessMomentum_eq` : every massless four-momentum is a
  rotation of the momentum along the z axis (axis `2`) with the same energy.
- `Lorentz.Vector.massShell_zero_eq_orbit_masslessMomentum` : the massless mass shell is the orbit
  of the momentum along the z axis (axis `2`) under the restricted Lorentz group.
- `Lorentz.Vector.orbit_neg_masslessMomentum` : in `3 + 1` dimensions and for `0 < E`, the orbit
  of `-masslessMomentum c E 2` is the negative-energy shell `-(massShell c 0)`.
- `Lorentz.Vector.stabilizer_masslessMomentum` : the little group is independent of the
  nonzero energy scale.

## iii. Table of contents

- A. The four-momentum along an axis
- B. Boosts along the axis
- C. Rotations
- D. The massless momentum orbit
- E. The massless little group

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {E : ℝ} {p : Vector d}

/-!

## A. The four-momentum along an axis

-/

/-- The four-momentum `(E / c) (1, 0, …, 1, …, 0)` of a massless particle of energy `E` moving
along the axis `i` of space, where `c` is the speed of light. -/
noncomputable def masslessMomentum (c : SpeedOfLight) (E : ℝ) (i : Fin d) : Vector d :=
  (E / c.val) • (basis (Sum.inl 0) + basis (Sum.inr i))

/-- The energy sets the scale of a fixed null vector along the chosen axis. -/
lemma masslessMomentum_eq_smul (c : SpeedOfLight) (E : ℝ) (i : Fin d) :
    masslessMomentum c E i = (E / c.val) • (basis (Sum.inl 0) + basis (Sum.inr i)) := rfl

/-- At zero energy the four-momentum is the tip of the light cone. -/
@[simp]
lemma masslessMomentum_zero_energy (c : SpeedOfLight) (i : Fin d) :
    masslessMomentum c 0 i = 0 := by
  rw [masslessMomentum_eq_smul, zero_div, zero_smul]

/-- The time component of the four-momentum along an axis is its energy divided by the speed of
light. -/
lemma timeComponent_masslessMomentum (i : Fin d) :
    (masslessMomentum c E i).timeComponent = E / c.val := by
  rw [masslessMomentum_eq_smul, timeComponent_smul, timeComponent_add,
    timeComponent_basis_sum_inl, timeComponent_basis_sum_inr, add_zero, mul_one]

/-- The time component of the four-momentum along an axis, as a component, is its energy divided by
the speed of light. -/
@[simp]
lemma masslessMomentum_apply_inl (i : Fin d) (μ : Fin 1) :
    masslessMomentum c E i (Sum.inl μ) = E / c.val := by
  rw [Fin.fin_one_eq_zero μ]
  exact timeComponent_masslessMomentum i

/-- The spatial components of the four-momentum along the axis `i`: the energy divided by the speed
of light along this axis, and zero along the other axes. -/
@[simp]
lemma masslessMomentum_apply_inr (i j : Fin d) :
    masslessMomentum c E i (Sum.inr j) = if j = i then E / c.val else 0 := by
  rw [masslessMomentum_eq_smul, apply_smul, apply_add, basis_apply, basis_apply]
  by_cases h : j = i <;> simp [h, Ne.symm]

/-- The momentum of the four-momentum along an axis is its energy divided by the speed of light,
times the unit vector along this axis. -/
@[simp]
lemma spatialPart_masslessMomentum (i : Fin d) :
    (masslessMomentum c E i).spatialPart = (E / c.val) • EuclideanSpace.single i 1 := by
  rw [masslessMomentum_eq_smul, spatialPart_smul, spatialPart_add, spatialPart_basis_inl,
    spatialPart_basis_inr, zero_add]

/-- For a positive energy, the four-momentum along an axis is on the massless mass shell. -/
lemma masslessMomentum_mem_massShell (hE : 0 < E) (i : Fin d) :
    masslessMomentum c E i ∈ massShell c 0 := by
  refine ⟨?_, by simpa using div_pos hE c.pos⟩
  rw [minkowskiProduct_self_eq_sq_sub, timeComponent_masslessMomentum,
    spatialPart_masslessMomentum, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, sq_abs, sub_self, zero_mul, zero_pow two_ne_zero]

/-!

## B. Boosts along the axis

-/

/-- The relativistic Doppler shift. Let a massless particle move along the axis `i`. Physlib's boost
`LorentzGroup.boostAxis i t` along this axis, with a real parameter `t ≠ 0`, divides the energy of
the particle by `t²`. For `t > 0` this boost has rapidity
`η = 2 log t`, so `t² = e^η` and the energy is multiplied by the Doppler factor `e^(-η)`. For
`t > 1` the energy decreases, a redshift. For `0 < t < 1` it increases, a blueshift. -/
lemma boostAxis_smul_masslessMomentum (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    LorentzGroup.boostAxis i t ht • masslessMomentum c E i = masslessMomentum c (E / t ^ 2) i := by
  ext μ
  rw [smul_eq_sum, Fintype.sum_sum_type]
  rcases μ with μ | j
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.fin_one_eq_zero μ,
      LorentzGroup.boostAxis_apply, Sum.inl.injEq, true_and, inv_pow, reduceCtorEq, and_false,
      ↓reduceIte, false_and, and_self, masslessMomentum_apply_inl, ite_mul, one_mul, zero_mul,
      Finset.sum_singleton, Sum.inr.injEq, masslessMomentum_apply_inr, mul_ite, neg_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    field_simp
    ring
  · by_cases hj : j = i
    · subst hj
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        LorentzGroup.boostAxis_apply, reduceCtorEq, Sum.inl.injEq, false_and, ↓reduceIte, and_self,
        true_and, inv_pow, and_false, masslessMomentum_apply_inl, ite_mul, neg_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_singleton, Sum.inr.injEq, masslessMomentum_apply_inr,
        mul_ite, one_mul, mul_zero, Finset.mem_univ]
      field_simp
      ring
    · simp [LorentzGroup.boostAxis_apply, hj]

/-!

## C. Rotations

-/

/-- In `3 + 1` dimensions, every four-momentum `p` on the massless mass shell is a rotation of the
four-momentum along the z axis (axis `2`) with the same energy. That energy is the speed of light
`c` times the time component of `p`. -/
lemma exists_rotation_smul_masslessMomentum_eq {p : Vector 3} (hp : p ∈ massShell c 0) :
    ∃ R : LorentzGroup.Rotations 3,
      R.1 • masslessMomentum c (c.val * p.timeComponent) 2 = p := by
  have hω := timeComponent_pos_of_mem_massShell hp
  have hnorm : ‖p.spatialPart‖ ^ 2 = p.timeComponent ^ 2 := by
    have h := minkowskiProduct_self_eq_of_mem_massShell hp
    rw [minkowskiProduct_self_eq_sq_sub, zero_mul, zero_pow two_ne_zero] at h
    linarith
  set n : Fin 3 → ℝ := fun i => p (Sum.inr i) / p.timeComponent
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    simp only [n, div_pow]
    field_simp
    linarith
  obtain ⟨a, b, h, hab⟩ := Lorentz.SL2C.exists_cayleyKleinRotation_apply_two n hn
  set R := Lorentz.SL2C.cayleyKleinRotation a b h
  refine ⟨R, eq_of_mem_massShell_of_spatialPart_eq (lorentzGroup_smul_mem_massShell
    (LorentzGroup.isOrthochronous_of_restricted ⟨_, LorentzGroup.rotations_subset_restricted 3 R.2⟩)
    (masslessMomentum_mem_massShell (mul_pos c.pos hω) 2)) hp ?_⟩
  ext i
  have hi := hab i
  simp only [n] at hi
  rw [spatialPart_apply_eq_toCoord, spatialPart_apply_eq_toCoord, smul_eq_sum, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  simp [LorentzGroup.rotation_val_inr_inl, hi, div_mul_cancel₀ _ hω.ne']

/-!

## D. The massless momentum orbit

-/

/-- In `3 + 1` dimensions, the massless mass shell is the orbit of the four-momentum along the
z axis (axis `2`), of any positive energy, under the restricted Lorentz group. A rotation sets the
direction of motion and a boost along it sets the energy. -/
lemma massShell_zero_eq_orbit_masslessMomentum (hE : 0 < E) :
    (massShell c 0 : Set (Vector 3)) =
      MulAction.orbit (LorentzGroup.restricted 3) (masslessMomentum c E 2) := by
  ext p
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := exists_rotation_smul_masslessMomentum_eq hp
    have hcω := mul_pos c.pos (timeComponent_pos_of_mem_massShell hp)
    set t := √(E / (c.val * p.timeComponent))
    have ht : t ≠ 0 := (Real.sqrt_pos.mpr (div_pos hE hcω)).ne'
    have hB : LorentzGroup.boostAxis 2 t ht • (masslessMomentum c E 2 : Vector 3) =
        masslessMomentum c (c.val * p.timeComponent) 2 := by
      rw [boostAxis_smul_masslessMomentum, Real.sq_sqrt (div_pos hE hcω).le,
        div_div_cancel₀ hE.ne']
    refine ⟨⟨R.1, LorentzGroup.rotations_subset_restricted 3 R.2⟩ *
      Lorentz.SL2C.toRestrictedLorentzGroup (Lorentz.SL2C.boostAxis 2 t ht), ?_⟩
    exact (mul_smul _ _ _).trans ((congrArg (R.1 • ·) hB).trans hR)
  · rintro ⟨Λ, rfl⟩
    exact lorentzGroup_smul_mem_massShell (LorentzGroup.isOrthochronous_of_restricted Λ)
      (masslessMomentum_mem_massShell hE (2 : Fin 3))

open scoped Pointwise

/-- The past light cone without its tip is one orbit, represented by the negative
of a positive-energy massless momentum along the z axis. -/
lemma orbit_neg_masslessMomentum (hE : 0 < E) :
    MulAction.orbit (LorentzGroup.restricted 3) (-masslessMomentum c E (2 : Fin 3)) =
      -(massShell c 0) :=
  orbit_neg_eq_of_massShell_eq_orbit
    (massShell_zero_eq_orbit_masslessMomentum (c := c) hE)

open Dimension UnitDependent LTMCTUnitChoices

/-- Membership in the negative-energy massless orbit is independent of units. -/
lemma mem_orbit_neg_masslessMomentum_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      0 < E.val ∧ p.val ∈ MulAction.orbit (LorentzGroup.restricted 3)
        (-masslessMomentum c E.val 2)) := by
  intro u v
  funext c E p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  have h := NNReal.coe_pos.mpr (dimScale_pos v u (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)))
  apply propext
  rw [mul_pos_iff_of_pos_left h]
  refine and_congr_right fun hp => ?_
  rw [orbit_neg_masslessMomentum (mul_pos h hp), orbit_neg_masslessMomentum hp]
  apply smul_mem_neg_massShell_iff (NNReal.coe_pos.mpr (dimScale_pos v u _))
  simp

/-!

## E. The massless little group

-/

open LorentzGroup

/-- For nonzero energy, the little group of the massless momentum is the stabilizer of the
null vector with time component one and unit spatial part along the axis `i`. Thus the little
group is independent of the energy. -/
lemma stabilizer_masslessMomentum (hE : E ≠ 0) (c : SpeedOfLight) (i : Fin d) :
    MulAction.stabilizer (restricted d) (masslessMomentum c E i) =
      MulAction.stabilizer (restricted d) (basis (Sum.inl 0) + basis (Sum.inr i)) := by
  ext Λ
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, masslessMomentum_eq_smul,
    Subgroup.smul_def, ← actionCLM_apply, map_smul, actionCLM_apply,
    (smul_right_injective (Vector d) (div_ne_zero hE c.pos.ne')).eq_iff, Subgroup.smul_def]

/-- Changing the units of energy and velocity leaves the massless little group unchanged.
At zero energy the entire restricted Lorentz group fixes the momentum. -/
lemma stabilizer_masslessMomentum_isDimensionallyCorrect (i : Fin d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      MulAction.stabilizer (restricted d) (masslessMomentum c E.val i)) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext E
  rw [scaleUnit_apply_fun_left, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  by_cases hE : E.val = 0
  · simp [hE]
  have h := dimScale_pos v u (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹))
  rw [stabilizer_masslessMomentum hE, stabilizer_masslessMomentum
    (mul_ne_zero (NNReal.coe_ne_zero.mpr h.ne') hE)]

end Vector

end Lorentz
