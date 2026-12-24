/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
public import Physlib.Relativity.SL2C.CayleyKlein
public import Physlib.Relativity.SL2C.Cover
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibFrontier.Relativity.SL2C.Basic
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
For `0 < E`, the four-momenta of the orbit of `masslessMomentum c E i` all have positive energy,
so no two of them are opposite.

With one dimension of space there are no rotations. There the massless mass shell splits into two
orbits, the particles moving left and right. The orbit is shown here in `3 + 1` dimensions. The
proof uses Physlib's rotations built from `SL(2, ℂ)`, which only exist in that case.

We then study the little group of a massless momentum: the restricted Lorentz transformations
that fix it. For any nonzero energy this is the same group, the stabilizer of the null vector
with time component one and unit spatial part along the chosen axis.

In `3 + 1` dimensions an `SL(2, ℂ)` matrix moves the momentum along the z axis to the null
momentum built from its second column, a two-component spinor. Every four-momentum on the
positive-energy massless shell is reached in this way. From the second-column formula we find the
lift of the little group to `SL(2, ℂ)`, the double cover of the restricted Lorentz group. For
the momentum along the z axis it consists of the lower triangular matrices
`!![star w, 0; z, w]`, with `w` a complex number of modulus `‖w‖ = 1` and `z` any complex number.
This is the double cover of the Euclidean group `ISO(2)` of the plane. The diagonal matrices
lift the rotations about the direction of motion. The matrices with `w = 1` lift the null
rotations, which play the role of the translations of the plane. The phase `w` multiplies under
composition, which leads to helicity (`Lorentz.Vector.helicityPhase`). Representations in which
the null rotations act nontrivially give the continuous-spin particles.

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
- `Lorentz.Vector.ne_neg_of_mem_orbit_masslessMomentum` : for `0 < E`, no four-momentum of the
  orbit of the massless momentum is minus another one, or minus itself.
- `Lorentz.Vector.stabilizer_masslessMomentum` : the little group is independent of the
  nonzero energy scale.
- `Lorentz.Vector.toLorentzGroup_smul_masslessMomentum` : an `SL(2, ℂ)` matrix moves the
  momentum along the z axis to the null momentum built from its second column.
- `Lorentz.Vector.exists_toLorentzGroup_smul_masslessMomentum_eq` : every four-momentum on the
  positive-energy massless shell is the image of the momentum along the z axis under an
  `SL(2, ℂ)` matrix.
- `Lorentz.Vector.toLorentzGroup_smul_masslessMomentum_eq_iff` : the light-front form of
  `toLorentzGroup_smul_masslessMomentum`, which singles out the matrices that move the momentum
  along the z axis to a given four-momentum.
- `Lorentz.Vector.mem_comap_stabilizer_masslessMomentum_iff` : the lifted little group of the
  momentum along the z axis consists of the lower triangular matrices with a bottom-right entry
  of modulus one.
- `Lorentz.Vector.mem_comap_stabilizer_masslessMomentum_iff_exists_eq` : its elements are
  `!![star w, 0; z, w]`, with `w` a complex number of modulus `‖w‖ = 1` and `z` any complex
  number. This is the double cover of `ISO(2)`.
- `Lorentz.Vector.mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum` : on the lifted
  little group the bottom-right entry is multiplicative, which leads to helicity.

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

/-- The Minkowski product of the four-momentum along the axis `i` with a four-vector `p` is the
energy divided by the speed of light, times the light-cone combination of `p` formed by its time
component minus its component along that axis. -/
lemma minkowskiProduct_masslessMomentum (i : Fin d) (p : Vector d) :
    ⟪masslessMomentum c E i, p⟫ₘ = E / c.val * (p (Sum.inl 0) - p (Sum.inr i)) := by
  rw [masslessMomentum_eq_smul, map_smul, map_add, _root_.smul_apply, _root_.add_apply,
    minkowskiProduct_basis_left, minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0,
    minkowskiMatrix.inr_i_inr_i, smul_eq_mul]
  ring

/-- The four-momentum along an axis is a null vector, for any energy. -/
@[simp]
lemma minkowskiProduct_masslessMomentum_self (i : Fin d) :
    ⟪masslessMomentum c E i, masslessMomentum c E i⟫ₘ = 0 := by
  simp [minkowskiProduct_masslessMomentum]

/-- A unit vector along a spatial axis transverse to the direction of motion has zero Minkowski
product with the four-momentum. So it satisfies the Lorenz condition, as a polarization of a
massless vector particle moving along the axis `i`. -/
lemma minkowskiProduct_masslessMomentum_basis_inr_of_ne {i j : Fin d} (h : j ≠ i) :
    ⟪masslessMomentum c E i, basis (Sum.inr j)⟫ₘ = 0 := by
  simp [h]

/-- For a nonzero energy, the four-momentum along an axis is not zero. -/
lemma masslessMomentum_ne_zero (hE : E ≠ 0) (i : Fin d) : masslessMomentum c E i ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Vector d => p (Sum.inl 0)) h
  simp only [masslessMomentum_apply_inl, zero_apply] at h0
  exact div_ne_zero hE c.val_ne_zero h0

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

/-- Take a positive energy `E` and the speed of light `c`. No four-momentum of the orbit of
`masslessMomentum c E i` is minus another one, or minus itself. Here `i` is the axis of motion.
All these four-momenta have positive energy, so none is minus another (`ne_neg_of_mem_orbit`).
In particular none of them is zero. -/
lemma ne_neg_of_mem_orbit_masslessMomentum (hE : 0 < E) (i : Fin d) {p' : Vector d}
    (hp : p ∈ MulAction.orbit (LorentzGroup.restricted d) (masslessMomentum c E i))
    (hp' : p' ∈ MulAction.orbit (LorentzGroup.restricted d) (masslessMomentum c E i)) :
    p ≠ -p' :=
  ne_neg_of_mem_orbit (minkowskiProduct_masslessMomentum_self i).ge
    (by rw [timeComponent_masslessMomentum]; exact div_pos hE c.pos) hp hp'

/-- That no two four-momenta of the positive-energy massless orbit are opposite holds in any
units of energy, velocity and momentum. -/
lemma ne_neg_of_mem_orbit_masslessMomentum_isDimensionallyCorrect (i : Fin d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) (p p' : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      0 < E.val → p.val ∈ MulAction.orbit (LorentzGroup.restricted d) (masslessMomentum c E.val i) →
        p'.val ∈ MulAction.orbit (LorentzGroup.restricted d) (masslessMomentum c E.val i) →
          p.val ≠ -p'.val) := by
  intro u v
  funext c E p p'
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE hp hp' => ne_neg_of_mem_orbit_masslessMomentum hE i hp hp',
    fun _ hE hp hp' => ne_neg_of_mem_orbit_masslessMomentum hE i hp hp'⟩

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

open MatrixGroups SL2C

/-- An `SL(2, ℂ)` matrix `A` moves the momentum of a massless particle of energy `E` along the
z axis, with `c` the speed of light, to the null momentum built from the second column of `A`.
The new time component is `(E / c) (‖A.1 0 1‖ ^ 2 + ‖A.1 1 1‖ ^ 2)`. The new x and y components
are `(E / c) (-2 Re(A.1 0 1 * star (A.1 1 1)))` and `(E / c) (2 Im(A.1 0 1 * star (A.1 1 1)))`.
The new z component is `(E / c) (‖A.1 1 1‖ ^ 2 - ‖A.1 0 1‖ ^ 2)`. So the massless momentum is
the square of a two-component spinor, the second column of `A`. -/
lemma toLorentzGroup_smul_masslessMomentum (A : SL(2, ℂ)) :
    toLorentzGroup A • masslessMomentum c E (2 : Fin 3) = (E / c.val) •
      ((‖A.1 0 1‖ ^ 2 + ‖A.1 1 1‖ ^ 2) • basis (Sum.inl 0) +
        (-2 * (A.1 0 1 * star (A.1 1 1)).re) • basis (Sum.inr 0) +
        (2 * (A.1 0 1 * star (A.1 1 1)).im) • basis (Sum.inr 1) +
        (‖A.1 1 1‖ ^ 2 - ‖A.1 0 1‖ ^ 2) • basis (Sum.inr 2)) := by
  rw [masslessMomentum_eq_smul, ← actionCLM_apply, map_smul, actionCLM_apply]
  congr 1
  ext μ
  have key : (((toLorentzGroup A).1 μ (Sum.inl 0) + (toLorentzGroup A).1 μ (Sum.inr 2) : ℝ) : ℂ) =
      match μ with
      | Sum.inl 0 => A.1 0 1 * star (A.1 0 1) + A.1 1 1 * star (A.1 1 1)
      | Sum.inr 0 => -(A.1 0 1 * star (A.1 1 1) + A.1 1 1 * star (A.1 0 1))
      | Sum.inr 1 => -(Complex.I * (A.1 0 1 * star (A.1 1 1) - A.1 1 1 * star (A.1 0 1)))
      | Sum.inr 2 => A.1 1 1 * star (A.1 1 1) - A.1 0 1 * star (A.1 0 1) := by
    rw [Complex.ofReal_add, toLorentzGroup_eq_trace, toLorentzGroup_eq_trace, ← add_div,
      ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add,
      PauliMatrix.trace_pauliSelfAdjoint'_mul_apply]
    rcases μ with μ | μ <;> fin_cases μ <;>
      simp [PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  have hμ : (toLorentzGroup A • (basis (Sum.inl 0) + basis (Sum.inr 2) : Vector 3)) μ =
      (toLorentzGroup A).1 μ (Sum.inl 0) + (toLorentzGroup A).1 μ (Sum.inr 2) := by
    simp [smul_eq_sum, basis_apply]
  rw [hμ]
  apply Complex.ofReal_injective
  rw [key]
  rcases μ with μ | μ <;> fin_cases μ <;> simp [basis_apply] <;>
    apply Complex.ext <;> simp [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply] <;>
    ring

/-- The transformation of the massless momentum by `SL(2, ℂ)` holds in any units of energy and
velocity. -/
lemma toLorentzGroup_smul_masslessMomentum_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      toLorentzGroup A • masslessMomentum c E.val (2 : Fin 3) = (E.val / c.val) •
        ((‖A.1 0 1‖ ^ 2 + ‖A.1 1 1‖ ^ 2) • basis (Sum.inl 0) +
          (-2 * (A.1 0 1 * star (A.1 1 1)).re) • basis (Sum.inr 0) +
          (2 * (A.1 0 1 * star (A.1 1 1)).im) • basis (Sum.inr 1) +
          (‖A.1 1 1‖ ^ 2 - ‖A.1 0 1‖ ^ 2) • basis (Sum.inr 2))) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, toLorentzGroup_smul_masslessMomentum]

/-- Every four-momentum on the positive-energy massless shell is the image of the reference
momentum under an `SL(2, ℂ)` matrix. The reference momentum is that of a massless particle of
positive energy `E` moving along the z axis, with `c` the speed of light. The matrix acts through
its Lorentz transformation `toLorentzGroup`. This lets a result about the reference momentum be
carried to every massless four-momentum. -/
lemma exists_toLorentzGroup_smul_masslessMomentum_eq (hE : 0 < E) {p : Vector 3}
    (hp : p ∈ massShell c 0) :
    ∃ A : SL(2, ℂ), toLorentzGroup A • masslessMomentum c E (2 : Fin 3) = p := by
  rw [massShell_zero_eq_orbit_masslessMomentum hE, MulAction.mem_orbit_iff] at hp
  obtain ⟨Λ, rfl⟩ := hp
  obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
  exact ⟨A, by rw [Subgroup.smul_def, coe_toRestrictedLorentzGroup]⟩

/-- That every massless four-momentum is an `SL(2, ℂ)` image of the reference momentum holds in
any units of energy, velocity and momentum. -/
lemma exists_toLorentzGroup_smul_masslessMomentum_eq_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      0 < E.val → p.val ∈ massShell c 0 →
        ∃ A : SL(2, ℂ), toLorentzGroup A • masslessMomentum c E.val (2 : Fin 3) = p.val) := by
  intro u v
  funext c E p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE hp => exists_toLorentzGroup_smul_masslessMomentum_eq hE hp,
    fun _ hE hp => exists_toLorentzGroup_smul_masslessMomentum_eq hE hp⟩

/-- The light-front form of `toLorentzGroup_smul_masslessMomentum`. Let `A` be an `SL(2, ℂ)`
matrix and `p` a four-momentum. Take the reference momentum of energy `E` along the z axis, with
`c` the speed of light. Then `A` moves it to `p` exactly when three conditions hold:
- `2 (E / c) ‖A.1 1 1‖ ^ 2` is the light-front momentum `p (Sum.inl 0) + p (Sum.inr 2)`;
- `2 (E / c) ‖A.1 0 1‖ ^ 2` is `p (Sum.inl 0) - p (Sum.inr 2)`;
- `2 (E / c) A.1 0 1 * star (A.1 1 1)` is the transverse momentum
  `-p (Sum.inr 0) + p (Sum.inr 1) I`. -/
lemma toLorentzGroup_smul_masslessMomentum_eq_iff (A : SL(2, ℂ)) (p : Vector 3) :
    toLorentzGroup A • masslessMomentum c E (2 : Fin 3) = p ↔
      2 * (E / c.val) * ‖A.1 1 1‖ ^ 2 = p (Sum.inl 0) + p (Sum.inr 2) ∧
      2 * (E / c.val) * ‖A.1 0 1‖ ^ 2 = p (Sum.inl 0) - p (Sum.inr 2) ∧
      ((2 * (E / c.val) : ℝ) : ℂ) * (A.1 0 1 * star (A.1 1 1)) =
        -p (Sum.inr 0) + p (Sum.inr 1) * Complex.I := by
  rw [toLorentzGroup_smul_masslessMomentum]
  constructor
  · rintro rfl
    refine ⟨by simp [basis_apply]; ring, by simp [basis_apply]; ring, ?_⟩
    apply Complex.ext <;> simp [basis_apply] <;> ring
  · rintro ⟨h1, h2, h3⟩
    have hre := congrArg Complex.re h3
    have him := congrArg Complex.im h3
    simp only [Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, RCLike.star_def, Complex.conj_re,
      Complex.conj_im] at hre him
    ext μ
    rcases μ with μ | μ <;> fin_cases μ <;> simp [basis_apply] <;> linarith

/-- The light-front form of the transformation of the massless momentum holds in any units of
energy and velocity. -/
lemma toLorentzGroup_smul_masslessMomentum_eq_iff_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      (toLorentzGroup A • masslessMomentum c E.val (2 : Fin 3) = p.val ↔
        2 * (E.val / c.val) * ‖A.1 1 1‖ ^ 2 = p.val (Sum.inl 0) + p.val (Sum.inr 2) ∧
        2 * (E.val / c.val) * ‖A.1 0 1‖ ^ 2 = p.val (Sum.inl 0) - p.val (Sum.inr 2) ∧
        ((2 * (E.val / c.val) : ℝ) : ℂ) * (A.1 0 1 * star (A.1 1 1)) =
          -p.val (Sum.inr 0) + p.val (Sum.inr 1) * Complex.I)) := by
  intro u v
  funext c E p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true (toLorentzGroup_smul_masslessMomentum_eq_iff A _)
    (toLorentzGroup_smul_masslessMomentum_eq_iff A _))

/-- The spinor of a massless four-momentum with positive light-front momentum. Let `p` be on the
massless mass shell with `p⁰ + p_z > 0`, where `p⁰` is `p (Sum.inl 0)` and `p_x`, `p_y`, `p_z`
are `p (Sum.inr 0)`, `p (Sum.inr 1)`, `p (Sum.inr 2)`. Let `E > 0` be the energy of the
momentum along the z axis and `c` the speed of light. Let the second column of an `SL(2, ℂ)`
matrix `A` be `(w / s, s)`, with `s = √(c (p⁰ + p_z) / (2 E))` and
`w = (-p_x + p_y I) c / (2 E)`. Then `A` moves the momentum along the z axis to `p`. -/
lemma toLorentzGroup_smul_masslessMomentum_eq_of_add_pos (hE : 0 < E) {p : Vector 3}
    (hp : p ∈ massShell c 0) (hp' : 0 < p (Sum.inl 0) + p (Sum.inr 2)) (A : SL(2, ℂ))
    (h01 : A.1 0 1 = (-p (Sum.inr 0) + p (Sum.inr 1) * Complex.I) * c.val / (2 * E) /
      ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ))
    (h11 : A.1 1 1 = ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)) :
    toLorentzGroup A • masslessMomentum c E (2 : Fin 3) = p := by
  have hc := c.pos
  have hnull := apply_inl_zero_sq_eq_sum_sq_of_mem_massShell_zero hp
  rw [Fin.sum_univ_three] at hnull
  have hw : ‖-(p (Sum.inr 0) : ℂ) + p (Sum.inr 1) * Complex.I‖ ^ 2 =
      p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_neg, Complex.normSq_add_mul_I, neg_sq]
  have hs := Real.sqrt_pos.mpr
    (by positivity : 0 < c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E))
  have hs2 := Real.sq_sqrt
    (by positivity : 0 ≤ c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E))
  have hcC : (c.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [toLorentzGroup_smul_masslessMomentum_eq_iff, h01, h11]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.star_def,
    Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_⟩
  · rw [sq_abs, hs2]
    field_simp
  · rw [div_pow, div_pow, mul_pow, hw, abs_of_pos hs, hs2, Complex.norm_two, abs_of_pos hE,
      abs_of_pos hc]
    field_simp
    linear_combination -hnull
  · push_cast
    field_simp

/-- The spinor of a massless particle moving along the negative z axis. Let `p` be on the
massless mass shell with `p⁰ + p_z ≤ 0`, where `p⁰` is `p (Sum.inl 0)` and `p_z` is
`p (Sum.inr 2)`. Let `E > 0` be the energy of the momentum along the z axis and `c` the speed of
light. Let the second column of an `SL(2, ℂ)` matrix `A` be `(√(c p⁰ / E), 0)`. Then `A` moves
the momentum along the z axis to `p`. -/
lemma toLorentzGroup_smul_masslessMomentum_eq_of_add_nonpos (hE : 0 < E) {p : Vector 3}
    (hp : p ∈ massShell c 0) (hp' : p (Sum.inl 0) + p (Sum.inr 2) ≤ 0) (A : SL(2, ℂ))
    (h01 : A.1 0 1 = ((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ)) (h11 : A.1 1 1 = 0) :
    toLorentzGroup A • masslessMomentum c E (2 : Fin 3) = p := by
  have hc := c.pos
  have hpos : 0 < p (Sum.inl 0) := timeComponent_pos_of_mem_massShell hp
  have hx := apply_inr_eq_of_mem_massShell_zero_of_add_nonpos hp hp' 0
  have hy := apply_inr_eq_of_mem_massShell_zero_of_add_nonpos hp hp' 1
  have hz := apply_inr_eq_of_mem_massShell_zero_of_add_nonpos hp hp' 2
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hx hy hz
  rw [toLorentzGroup_smul_masslessMomentum_eq_iff, h01, h11]
  simp only [norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ c.val * p (Sum.inl 0) / E), star_zero, mul_zero, hx, hy, hz]
  refine ⟨by ring, by field_simp; ring, by simp⟩

/-- The spinor of a massless four-momentum with positive light-front momentum is the same in any
units of energy, velocity and momentum. -/
lemma toLorentzGroup_smul_masslessMomentum_eq_of_add_pos_isDimensionallyCorrect
    (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      0 < E.val → p.val ∈ massShell c 0 → 0 < p.val (Sum.inl 0) + p.val (Sum.inr 2) →
      A.1 0 1 = (-p.val (Sum.inr 0) + p.val (Sum.inr 1) * Complex.I) * c.val / (2 * E.val) /
        ((√(c.val * (p.val (Sum.inl 0) + p.val (Sum.inr 2)) / (2 * E.val)) : ℝ) : ℂ) →
      A.1 1 1 = ((√(c.val * (p.val (Sum.inl 0) + p.val (Sum.inr 2)) / (2 * E.val)) : ℝ) : ℂ) →
      toLorentzGroup A • masslessMomentum c E.val (2 : Fin 3) = p.val) := by
  intro u v
  funext c E p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE hp hp' h01 h11 =>
      toLorentzGroup_smul_masslessMomentum_eq_of_add_pos hE hp hp' A h01 h11,
    fun _ hE hp hp' h01 h11 =>
      toLorentzGroup_smul_masslessMomentum_eq_of_add_pos hE hp hp' A h01 h11⟩

/-- The spinor of a massless particle moving along the negative z axis is the same in any units
of energy, velocity and momentum. -/
lemma toLorentzGroup_smul_masslessMomentum_eq_of_add_nonpos_isDimensionallyCorrect
    (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      0 < E.val → p.val ∈ massShell c 0 → p.val (Sum.inl 0) + p.val (Sum.inr 2) ≤ 0 →
      A.1 0 1 = ((√(c.val * p.val (Sum.inl 0) / E.val) : ℝ) : ℂ) → A.1 1 1 = 0 →
      toLorentzGroup A • masslessMomentum c E.val (2 : Fin 3) = p.val) := by
  intro u v
  funext c E p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE hp hp' h01 h11 =>
      toLorentzGroup_smul_masslessMomentum_eq_of_add_nonpos hE hp hp' A h01 h11,
    fun _ hE hp hp' h01 h11 =>
      toLorentzGroup_smul_masslessMomentum_eq_of_add_nonpos hE hp hp' A h01 h11⟩

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed
of light. An `SL(2, ℂ)` matrix `A` leaves its four-momentum unchanged exactly when it is lower
triangular with a bottom-right entry of modulus one. By `toLorentzGroup_smul_masslessMomentum`,
the energy is unchanged exactly when `‖A.1 0 1‖ ^ 2 + ‖A.1 1 1‖ ^ 2 = 1`, and the z component
exactly when `‖A.1 1 1‖ ^ 2 - ‖A.1 0 1‖ ^ 2 = 1`. These matrices form the double cover of the
Euclidean group `ISO(2)` of the plane. -/
lemma mem_comap_stabilizer_masslessMomentum_iff (hE : E ≠ 0) (A : SL(2, ℂ)) :
    A ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup ↔ A.1 0 1 = 0 ∧ ‖A.1 1 1‖ = 1 := by
  have hA : (toRestrictedLorentzGroup A : LorentzGroup 3) = toLorentzGroup A := rfl
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def, hA,
    toLorentzGroup_smul_masslessMomentum,
    masslessMomentum_eq_smul,
    (smul_right_injective (Vector 3) (div_ne_zero hE c.pos.ne')).eq_iff]
  constructor
  · intro h
    have h0 := congrArg (fun p : Vector 3 => p (Sum.inl 0)) h
    have h3 := congrArg (fun p : Vector 3 => p (Sum.inr 2)) h
    simp [basis_apply] at h0 h3
    refine ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)), ?_⟩
    nlinarith [norm_nonneg (A.1 1 1)]
  · rintro ⟨hb, hd⟩
    simp [hb, hd]

/-- For nonzero energy, the `SL(2, ℂ)` matrices that fix the momentum along the z axis are
exactly `!![star w, 0; z, w]`, for a complex number `w` with `‖w‖ = 1` and any complex `z`.
The diagonal matrices, with `w = exp(i θ / 2)`, lift the rotations by the angle `θ` about the
direction of motion. The matrices with `w = 1` lift the null rotations, the translations of
`ISO(2)`. -/
lemma mem_comap_stabilizer_masslessMomentum_iff_exists_eq (hE : E ≠ 0) (A : SL(2, ℂ)) :
    A ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup ↔ ∃ w z : ℂ, ‖w‖ = 1 ∧ A.1 = !![star w, 0; z, w] := by
  rw [mem_comap_stabilizer_masslessMomentum_iff hE]
  constructor
  · rintro ⟨hb, hd⟩
    have hdet : A.1 0 0 * A.1 1 1 = 1 := by
      have h := A.2
      rwa [Matrix.det_fin_two, hb, zero_mul, sub_zero] at h
    have hw : star (A.1 1 1) * A.1 1 1 = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
      norm_num
    have ha : A.1 0 0 = star (A.1 1 1) :=
      mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hdet) (hdet.trans hw.symm)
    refine ⟨A.1 1 1, A.1 1 0, hd, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb]
  · rintro ⟨w, z, hw, h⟩
    simp [h, hw]

/-- Let `B` be in the lifted little group of the massless momentum along the z axis, with
nonzero energy. Then for any `SL(2, ℂ)` matrix `A`, the bottom-right entry of `A * B` is the
product of the bottom-right entries `A.1 1 1` and `B.1 1 1`. On the lifted little group,
`B.1 = !![star w, 0; z, w]` with `‖w‖ = 1` and `z` any complex number, so `B.1 1 1 = w`. So
`w` defines a group homomorphism to the unit circle, `Lorentz.Vector.helicityPhase`. -/
lemma mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum (hE : E ≠ 0)
    (A : SL(2, ℂ)) {B : SL(2, ℂ)}
    (hB : B ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    (A * B).1 1 1 = A.1 1 1 * B.1 1 1 := by
  rw [mem_comap_stabilizer_masslessMomentum_iff hE] at hB
  simp [Matrix.mul_apply, Fin.sum_univ_two, hB.1]

/-- Whether an `SL(2, ℂ)` matrix fixes the massless momentum along the z axis does not depend on
the units of energy and velocity. -/
lemma mem_comap_stabilizer_masslessMomentum_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      A ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E.val (2 : Fin 3))).comap
        toRestrictedLorentzGroup) := by
  intro u v
  funext c E
  have h := congrFun (congrFun (stabilizer_masslessMomentum_isDimensionallyCorrect
    (d := 3) 2 u v) c) E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left] at h ⊢
  rw [h]

/-- The explicit form of the lifted massless little group holds in any units of energy and
velocity. -/
lemma mem_comap_stabilizer_masslessMomentum_iff_exists_eq_isDimensionallyCorrect
    (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      E.val ≠ 0 → (A ∈ (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup ↔
        ∃ w z : ℂ, ‖w‖ = 1 ∧ A.1 = !![star w, 0; z, w])) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE A,
    fun _ hE => mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE A⟩

/-- For a matrix `B` in the lifted massless little group and any `SL(2, ℂ)` matrix `A`, the
bottom-right entry of `A * B` is the product of the bottom-right entries `A.1 1 1` and
`B.1 1 1`, in any units of energy and velocity. -/
lemma mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum_isDimensionallyCorrect
    (A B : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      E.val ≠ 0 → B ∈ (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup →
        (A * B).1 1 1 = A.1 1 1 * B.1 1 1) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum hE A,
    fun _ hE => mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum hE A⟩

end Vector

end Lorentz
