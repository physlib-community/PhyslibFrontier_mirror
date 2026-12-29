/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardBoost
public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import PhyslibFrontier.Relativity.SL2C.AxisAngleRotation
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
/-!

# The light-front boost of a massive particle

## i. Overview

Wigner's one-particle states of a massive particle are built from its states at rest. For each
four-momentum `p` on the positive-energy mass shell one chooses a Lorentz transformation taking
the rest momentum to `p`. The standard boost `Lorentz.ISL2C.standardBoost` is the pure boost from
rest. A second common choice is the light-front boost `Lorentz.ISL2C.massiveLightFrontBoost`,
which we give here in the double cover `SL(2, ℂ)`. It is the massive counterpart of the
light-front boost `Lorentz.ISL2C.lightFrontBoost` of a massless particle. The spin it defines is
the light-front spin, used in light-front quantum mechanics.

We write `p⁰` for `p (Sum.inl 0)` and `p_x`, `p_y`, `p_z` for `p (Sum.inr 0)`, `p (Sum.inr 1)`,
`p (Sum.inr 2)`. A massive particle moves slower than light. So its light-front momentum
`p⁰ + p_z` is positive on the whole mass shell
(`Lorentz.Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell`). There the light-front boost
is the upper triangular matrix `!![s⁻¹, w / s; 0, s]`. Here `m` is the mass, `c` the speed of
light, `s = √((p⁰ + p_z) / (m c))` and `w = (-p_x + p_y I) / (m c)`. The diagonal part is a boost
along the z axis, and the off-diagonal entry adds a transverse momentum. Where the light-front
momentum is not positive, off the mass shell, the light-front boost is the identity.

Unlike the massless one, the massive light-front boost needs no special ray. It is continuous on
the whole massive orbit and a measurable function of the four-momentum. So the one-particle
representations built on it are strongly continuous, as for the standard boost.

The upper triangular `SL(2, ℂ)` matrices with a positive real diagonal are the light-front boosts.
They form a group. The light-front boost at `p` is the only one taking the rest momentum to `p`.
So the Wigner element of a light-front boost is the identity at every momentum. This Wigner element
is the little-group element that a Lorentz transformation induces at a momentum. A light-front
boost, for example a boost along the z axis, therefore leaves the light-front spin of every
massive particle unchanged. With the standard boost, a boost along the z axis turns the spin of a
particle moving transversely. More generally, let the Lorentz part be any upper triangular matrix.
Its bottom-right entry is a positive number times the phase `exp((θ / 2) I)`. Then the Wigner
element is the lifted rotation by `θ` about the z axis, the same at every momentum. For example, a
rotation about the z axis is its own Wigner element.

At each four-momentum on the mass shell the light-front boost and the standard boost differ by a
lifted rotation, the Melosh rotation. It turns canonical spin into light-front spin. Multiplying the
two boosts out gives its matrix. With `p⁺ = p⁰ + p_z` it is

  `!![p⁺ + m c, p_x - p_y I; -p_x - p_y I, p⁺ + m c] / √(2 p⁺ (p⁰ + m c))`.

Its diagonal entries are real and positive, and its off-diagonal entries carry the transverse
momentum. For a particle moving along the z axis both boosts are the same boost along the z axis.
The Melosh rotation is the identity exactly for these momenta.

In terms of Pauli matrices the Melosh rotation is
`(p⁺ + m c) • 1 - I • vectorMatrix ![p_y, -p_x, 0]` divided by `√(2 p⁺ (p⁰ + m c))`, with `I` the
imaginary unit. Here `PauliMatrix.vectorMatrix` gives the matrix `u⃗·σ⃗` of a three-vector `u`,
with `σ⃗` the Pauli matrices. The three-vector `![p_y, -p_x, 0]` is `p⃗ × ẑ`. So the Melosh
rotation is a rotation about the axis `p⃗ × ẑ`, perpendicular to the momentum and to the z axis.
Its angle is `θ = 2 arctan (√(p_x² + p_y²) / (p⁺ + m c))`. In
`SL(2, ℂ)` it is the lifted rotation `Lorentz.SL2C.axisAngleRotation` by this angle about a unit
vector along `p⃗ × ẑ`. Its Lorentz transformation leaves this axis and the time direction unchanged.

Physlib sends a four-momentum `p` to the Hermitian matrix `p⁰ - p⃗·σ⃗`. With the opposite sign,
used by Polyzou, Glöckle and Witała, the light-front boosts are lower triangular.

## ii. Key results

- `Lorentz.ISL2C.massiveLightFrontBoost` : the light-front boost, as standard Lorentz
  transformations of the massive orbit.
- `Lorentz.ISL2C.coe_massiveLightFrontBoost` : its matrix where the light-front momentum is
  positive.
- `Lorentz.ISL2C.massiveLightFrontBoost_toLorentzGroup_smul_restMomentum` : the light-front boost
  at a four-momentum is the only light-front boost that takes the rest momentum to it.
- `Lorentz.ISL2C.massiveLightFrontBoost_restMomentum` : at rest it is the identity.
- `Lorentz.ISL2C.wignerElement_massiveLightFrontBoost_eq_rotationAxis` : the Wigner element of an
  upper triangular transformation is a lifted rotation about the z axis, at every momentum.
- `Lorentz.ISL2C.wignerElement_massiveLightFrontBoost` : the Wigner element of a light-front boost
  is the identity.
- `Lorentz.ISL2C.wignerElement_massiveLightFrontBoost_ofSL2C_boostAxis_two` : boosts along the z
  axis leave the light-front spin unchanged.
- `Lorentz.ISL2C.wignerElement_massiveLightFrontBoost_ofSL2C_rotationAxis_two` : a rotation about
  the z axis is its own Wigner element.
- `Lorentz.ISL2C.continuousOn_coe_massiveLightFrontBoost` : it is continuous where the light-front
  momentum is positive.
- `Lorentz.ISL2C.continuousAt_coe_massiveLightFrontBoost` : it is continuous along the massive
  orbit.
- `Lorentz.ISL2C.measurable_coe_massiveLightFrontBoost` : it is measurable.
- `Lorentz.ISL2C.coe_massiveLightFrontBoost_inv_mul_standardBoost_mem_specialUnitaryGroup` : the
  Melosh rotation between the light-front boost and the standard boost lies in `SU(2)`.
- `Lorentz.ISL2C.massiveLightFrontBoost_eq_standardBoost` : along the z axis the light-front boost
  is the standard boost.
- `Lorentz.ISL2C.coe_massiveLightFrontBoost_inv_mul_standardBoost` : the matrix of the Melosh
  rotation.
- `Lorentz.ISL2C.massiveLightFrontBoost_inv_mul_standardBoost_eq_one_iff` : the Melosh rotation is
  the identity exactly for momenta along the z axis.
- `Lorentz.ISL2C.coe_massiveLightFrontBoost_inv_mul_standardBoost_eq_smul_sub` : the matrix of
  the Melosh rotation in terms of Pauli matrices.
- `Lorentz.ISL2C.massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation` : the Melosh
  rotation is the lifted rotation about a unit vector along `p⃗ × ẑ`.
- `Lorentz.ISL2C.exists_massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation` : such
  a unit vector exists at every momentum.
- `Lorentz.ISL2C.toLorentzGroup_massiveLightFrontBoost_inv_mul_standardBoost_smul_of_apply_inr_eq` :
  its Lorentz transformation leaves the axis `p⃗ × ẑ` unchanged.

## iii. Table of contents

- A. The light-front boost
- B. The light-front boost is the unique light-front boost to each momentum
- C. Wigner elements of upper triangular transformations
- D. Continuity and measurability
- E. Comparison with the standard boost
- F. The Melosh rotation about a transverse axis

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (64),
  the light-front boost of a massive particle in `SL(2, ℂ)`.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E64>. Section 4, equation (71), the generalized
  Melosh rotations between two choices of boosts, and the Melosh rotation between canonical and
  light-front spin. <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E71>. The explicit matrix of
  the Melosh rotation is computed here from this definition. Section 5.3, after equation (123), the
  light-front boosts form a group and their Wigner rotations are the identity.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E123>. [ref: polyzou2012_spin]
* Wikipedia contributors, Pauli matrices, subsection Exponential of a Pauli vector (the lifted
  rotation `cos (θ / 2) - I sin (θ / 2) (u⃗·σ⃗)` about the unit vector `u`, against which the
  Melosh matrix is compared here).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Exponential_of_a_Pauli_vector>.
  [ref: wikipedia_pauli_matrices]
* Wikipedia contributors, Axis–angle representation, section Rotation vector (a rotation given by
  its axis and its angle).
  <https://en.wikipedia.org/wiki/Axis%E2%80%93angle_representation#Rotation_vector>.
  [ref: wikipedia_axis_angle_representation]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (10), the standard Lorentz transformations.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup Matrix Complex
open scoped Lorentz.Vector

/-!

## A. The light-front boost

-/

/-- The light-front boost of a particle of positive mass `m`, with `c` the speed of light. Let
`p⁰` be the time component `p (Sum.inl 0)` and `p_x`, `p_y`, `p_z` the spatial components
`p (Sum.inr 0)`, `p (Sum.inr 1)`, `p (Sum.inr 2)`. Where the light-front momentum `p⁰ + p_z` is
positive, the light-front boost at `p` is the upper triangular matrix `!![s⁻¹, w / s; 0, s]`.
Here `s = √((p⁰ + p_z) / (m c))` and `w = (-p_x + p_y I) / (m c)`. This covers the whole mass
shell. Elsewhere it is the identity. -/
noncomputable def massiveLightFrontBoost (c : SpeedOfLight) {m : ℝ} (hm : 0 < m) :
    StandardLorentzTransformation (Vector.restMomentum c m : Vector 3) where
  toFun p :=
    if hp : 0 < p (Sum.inl 0) + p (Sum.inr 2) then
      .mk !![((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)⁻¹,
          (-p (Sum.inr 0) + p (Sum.inr 1) * I) / (m * c.val) /
            ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ);
          0, ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)] (by
        have hs : ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hp (mul_pos hm c.pos))).ne'
        rw [det_fin_two_of, mul_zero, sub_zero, inv_mul_cancel₀ hs])
    else 1
  smul_eq p hp := by
    rw [← Vector.massShell_eq_orbit_restMomentum hm] at hp
    simp only [Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 2,
      ↓reduceDIte]
    rw [Subgroup.smul_def, coe_toRestrictedLorentzGroup]
    exact Vector.toLorentzGroup_smul_restMomentum_eq_of_mem_massShell hm hp _ rfl rfl rfl

variable {c : SpeedOfLight} {m : ℝ} (hm : 0 < m) {p : Vector 3}

/-- Where the light-front momentum `p⁰ + p_z` of the four-momentum `p` is positive, the matrix of
the light-front boost is `!![s⁻¹, w / s; 0, s]`. Here `p⁰` is `p (Sum.inl 0)` and `p_x`, `p_y`,
`p_z` are `p (Sum.inr 0)`, `p (Sum.inr 1)`, `p (Sum.inr 2)`. The number `s` is
`√((p⁰ + p_z) / (m c))`, with `m` the mass and `c` the speed of light. The entry `w` is
`(-p_x + p_y I) / (m c)`. -/
lemma coe_massiveLightFrontBoost (hp : 0 < p (Sum.inl 0) + p (Sum.inr 2)) :
    (massiveLightFrontBoost c hm p).1 =
      !![((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)⁻¹,
        (-p (Sum.inr 0) + p (Sum.inr 1) * I) / (m * c.val) /
          ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ);
        0, ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)] := by
  simp only [massiveLightFrontBoost, hp, ↓reduceDIte, SpecialLinearGroup.coe_mk]

/-- Where the light-front momentum `p⁰ + p_z` of the four-momentum `p` is not positive, the
light-front boost is the identity. Here `p⁰` is `p (Sum.inl 0)` and `p_z` is `p (Sum.inr 2)`.
Such four-momenta are not on the mass shell. -/
lemma massiveLightFrontBoost_of_nonpos (hp : p (Sum.inl 0) + p (Sum.inr 2) ≤ 0) :
    massiveLightFrontBoost c hm p = 1 := by
  simp only [massiveLightFrontBoost, not_lt.mpr hp, ↓reduceDIte]

/-!

## B. The light-front boost is the unique light-front boost to each momentum

-/

/-- Let `A` be an upper triangular `SL(2, ℂ)` matrix whose bottom-right entry is a positive real
number `r`. Such a matrix is a light-front boost. Then the light-front boost at the four-momentum
`toLorentzGroup A • restMomentum c m` is `A` itself. Here `m` is the mass and `c` the speed of
light. So the light-front boost at a four-momentum is the only light-front boost that takes the
rest momentum to it. -/
lemma massiveLightFrontBoost_toLorentzGroup_smul_restMomentum {A : SL(2, ℂ)} (h10 : A.1 1 0 = 0)
    {r : ℝ} (hr : 0 < r) (h11 : A.1 1 1 = r) :
    massiveLightFrontBoost c hm (toLorentzGroup A • Vector.restMomentum c m) = A := by
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  have h := Vector.toHermitianMatrix_toLorentzGroup_smul_restMomentum (c := c) (m := m) A
  generalize toLorentzGroup A • (Vector.restMomentum c m : Vector 3) = p at h ⊢
  rw [Vector.toHermitianMatrix_eq_of] at h
  have hplus := congrFun (congrFun h 1) 1
  have hw := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11] at hplus hw
  have hplusR : p (Sum.inl 0) + p (Sum.inr 2) = m * c.val * r ^ 2 := by
    have h' : ((p (Sum.inl 0) + p (Sum.inr 2) : ℝ) : ℂ) = ((m * c.val * r ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [hplus]
      ring
    exact_mod_cast h'
  have hs : √((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) = r := by
    rw [hplusR, mul_div_cancel_left₀ _ hmc.ne', Real.sqrt_sq hr.le]
  have hdet : A.1 0 0 * r = 1 := by
    have h := A.2
    rwa [det_fin_two, h10, h11, mul_zero, sub_zero] at h
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hcC : (c.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr c.pos.ne'
  refine Subtype.ext ?_
  rw [coe_massiveLightFrontBoost hm (by rw [hplusR]; positivity), hs]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_zero, empty_val',
      cons_val_fin_one]
    exact (eq_inv_of_mul_eq_one_left hdet).symm
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_one,
      cons_val_zero, empty_val', cons_val_fin_one, hw]
    field_simp
  · simp [h10]
  · simp [h11]

/-- The light-front boost at the rest momentum is the identity. A particle at rest needs no
boost. -/
@[simp]
lemma massiveLightFrontBoost_restMomentum :
    massiveLightFrontBoost c hm (Vector.restMomentum c m) = 1 := by
  simpa using massiveLightFrontBoost_toLorentzGroup_smul_restMomentum hm (A := 1) (by simp)
    one_pos (by simp)

/-!

## C. Wigner elements of upper triangular transformations

-/

/-- Let `g` be a Poincaré transformation whose Lorentz part is upper triangular in `SL(2, ℂ)`.
Write its bottom-right entry as a positive real number `r` times the phase `exp((θ / 2) I)`. Take
the light-front boosts as the standard transformations. Then at every four-momentum `p` on the
positive-energy mass shell, the Wigner element of `g` is the lifted rotation by `θ` about the z
axis. So these transformations turn the light-front spin of every massive particle by the same
rotation about the z axis, whatever its momentum. -/
lemma wignerElement_massiveLightFrontBoost_eq_rotationAxis {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (h11 : g.lorentz.1 1 1 = r * Complex.exp ((θ / 2 : ℝ) * I)) (hp : p ∈ Vector.massShell c m) :
    wignerElement (massiveLightFrontBoost c hm) g p = rotationAxis 2 θ := by
  have hp' := Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 2
  set s := √((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val))
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hp' (mul_pos hm c.pos))
  have hL := coe_massiveLightFrontBoost (c := c) hm hp'
  have hR := rotationAxis_neg 2 θ
  have hM10 : (g.lorentz * massiveLightFrontBoost c hm p * (rotationAxis 2 θ)⁻¹).1 1 0 = 0 := by
    simp [SpecialLinearGroup.coe_mul, hL, ← hR, Matrix.mul_apply, h10,
      coe_rotationAxis_two_one_zero]
  have hM11 : (g.lorentz * massiveLightFrontBoost c hm p * (rotationAxis 2 θ)⁻¹).1 1 1 =
      ((r * s : ℝ) : ℂ) := by
    simp only [SpecialLinearGroup.coe_mul, hL, ← hR, Matrix.mul_apply, Fin.sum_univ_two, h10,
      h11, coe_rotationAxis_two_zero_one, coe_rotationAxis_two_one_one]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, zero_mul, mul_zero, zero_add, add_zero, ofReal_mul, s]
    have he : Complex.exp ((θ / 2 : ℝ) * I) * Complex.exp ((-θ / 2 : ℝ) * I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      push_cast
      ring_nf
    linear_combination (r : ℂ) * ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ) *
      he
  have hgp : momentumAction.smul g p =
      toLorentzGroup (g.lorentz * massiveLightFrontBoost c hm p * (rotationAxis 2 θ)⁻¹) •
        Vector.restMomentum c m := by
    rw [map_mul, mul_smul, toLorentzGroup_smul_eq_of_mem_comap_stabilizer
      (inv_mem (Vector.rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' 2 θ)), map_mul,
      mul_smul, (massiveLightFrontBoost c hm).toLorentzGroup_smul_eq
      (by rwa [← Vector.massShell_eq_orbit_restMomentum hm]),
      momentumAction_smul, Subgroup.smul_def, coe_toRestrictedLorentzGroup]
  rw [wignerElement_eq_iff, hgp,
    massiveLightFrontBoost_toLorentzGroup_smul_restMomentum hm hM10 (mul_pos hr hs) hM11]

/-- Let `g` be a Poincaré transformation whose Lorentz part is an upper triangular `SL(2, ℂ)`
matrix with a positive real bottom-right entry `r`. Such a matrix is a light-front boost. Take the
light-front boosts as the standard transformations. Then at every four-momentum `p` on the
positive-energy mass shell, the Wigner element of `g` is the identity. So light-front boosts leave
the light-front spin of a massive particle unchanged. -/
lemma wignerElement_massiveLightFrontBoost {g : ISL2C} (h10 : g.lorentz.1 1 0 = 0) {r : ℝ}
    (hr : 0 < r) (h11 : g.lorentz.1 1 1 = r) (hp : p ∈ Vector.massShell c m) :
    wignerElement (massiveLightFrontBoost c hm) g p = 1 := by
  rw [wignerElement_massiveLightFrontBoost_eq_rotationAxis hm h10 hr 0
    (by rw [h11]; simp) hp, rotationAxis_zero_angle]

/-- Take the light-front boosts as the standard transformations. Consider a boost along the z axis.
Its lift is Physlib's `SL2C.boostAxis 2 t`, the diagonal matrix `diag(t, t⁻¹)`. For `t > 0` its
rapidity is `2 log t`. This boost has the identity as its Wigner element, at every four-momentum
`p` on the positive-energy mass shell. So boosts along the z axis leave the light-front spin
unchanged. -/
lemma wignerElement_massiveLightFrontBoost_ofSL2C_boostAxis_two {t : ℝ} (ht : 0 < t)
    (hp : p ∈ Vector.massShell c m) :
    wignerElement (massiveLightFrontBoost c hm) (ofSL2C (SL2C.boostAxis 2 t ht.ne')) p = 1 :=
  wignerElement_massiveLightFrontBoost hm (by simp) (inv_pos.mpr ht) (by simp) hp

/-- Take the light-front boosts as the standard transformations. Consider the lifted rotation
`rotationAxis 2 θ` by the angle `θ` about the z axis. Its Wigner element is this rotation itself,
at every four-momentum `p` on the positive-energy mass shell. So a rotation about the z axis turns
the light-front spin of every massive particle by the same angle, whatever its momentum. -/
lemma wignerElement_massiveLightFrontBoost_ofSL2C_rotationAxis_two (θ : ℝ)
    (hp : p ∈ Vector.massShell c m) :
    wignerElement (massiveLightFrontBoost c hm) (ofSL2C (rotationAxis 2 θ)) p =
      rotationAxis 2 θ :=
  wignerElement_massiveLightFrontBoost_eq_rotationAxis hm
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_zero]) one_pos θ
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_one, ofReal_one, one_mul]) hp

/-!

## D. Continuity and measurability

-/

/-- The matrix of the light-front boost depends continuously on the four-momentum `p` wherever the
light-front momentum `p⁰ + p_z` is positive. Here `p⁰` is `p (Sum.inl 0)` and `p_z` is
`p (Sum.inr 2)`. This contains the whole mass shell. -/
lemma continuousOn_coe_massiveLightFrontBoost :
    ContinuousOn (fun p => (massiveLightFrontBoost c hm p).1)
      {p : Vector 3 | 0 < p (Sum.inl 0) + p (Sum.inr 2)} := by
  have hp0 : Continuous fun p : Vector 3 => p (Sum.inl 0) + p (Sum.inr 2) :=
    ((Vector.coordCLM _).continuous).add (Vector.coordCLM _).continuous
  have hs : ContinuousOn
      (fun p : Vector 3 => ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ))
      {p : Vector 3 | 0 < p (Sum.inl 0) + p (Sum.inr 2)} :=
    (continuous_ofReal.comp ((hp0.div_const _).sqrt)).continuousOn
  have hs0 : ∀ p ∈ {p : Vector 3 | 0 < p (Sum.inl 0) + p (Sum.inr 2)},
      ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ) ≠ 0 := fun p hp =>
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hp (mul_pos hm c.pos))).ne'
  have hw : Continuous fun p : Vector 3 =>
      (-p (Sum.inr 0) + p (Sum.inr 1) * I) / (m * c.val) :=
    ((continuous_ofReal.comp (Vector.coordCLM _).continuous).neg.add
      ((continuous_ofReal.comp (Vector.coordCLM _).continuous).mul continuous_const)).div_const _
  refine ContinuousOn.congr (f := fun p => !![
      ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)⁻¹,
      (-p (Sum.inr 0) + p (Sum.inr 1) * I) / (m * c.val) /
        ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ);
      0, ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)]) ?_
    fun p hp => coe_massiveLightFrontBoost hm hp
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hs.inv₀ hs0
  · exact hw.continuousOn.div hs hs0
  · exact continuousOn_const
  · exact hs

/-- Along the orbit of the rest momentum, the matrix of the light-front boost depends continuously
on the four-momentum at every four-momentum `k` of the orbit. -/
lemma continuousAt_coe_massiveLightFrontBoost
    (k : MulAction.orbit (restricted 3) (Vector.restMomentum c m)) :
    ContinuousAt (fun p : MulAction.orbit (restricted 3) (Vector.restMomentum c m) =>
      (massiveLightFrontBoost c hm p.1).1) k := by
  have hp0 : Continuous fun p : Vector 3 => p (Sum.inl 0) + p (Sum.inr 2) :=
    ((Vector.coordCLM _).continuous).add (Vector.coordCLM _).continuous
  have hk : 0 < k.1 (Sum.inl 0) + k.1 (Sum.inr 2) := by
    refine Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell (c := c) hm.ne' ?_ 2
    rw [Vector.massShell_eq_orbit_restMomentum hm]
    exact k.2
  exact ((continuousOn_coe_massiveLightFrontBoost hm).continuousAt
    ((isOpen_lt continuous_const hp0).mem_nhds hk)).comp continuous_subtypeVal.continuousAt

/-- The matrix of the light-front boost is a measurable function of the four-momentum. This is
needed to integrate wave functions built with it over the massive orbit. -/
lemma measurable_coe_massiveLightFrontBoost :
    Measurable fun p => (massiveLightFrontBoost c hm p).1 := by
  have h : (fun p => (massiveLightFrontBoost c hm p).1) = fun p : Vector 3 =>
      if 0 < p (Sum.inl 0) + p (Sum.inr 2) then
        !![((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)⁻¹,
          (-p (Sum.inr 0) + p (Sum.inr 1) * I) / (m * c.val) /
            ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ);
          0, ((√((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) : ℝ) : ℂ)]
      else 1 := by
    funext p
    split_ifs with h1
    · exact coe_massiveLightFrontBoost hm h1
    · rw [massiveLightFrontBoost_of_nonpos hm (not_lt.mp h1), SpecialLinearGroup.coe_one]
  have hcoord (μ : Fin 1 ⊕ Fin 3) : Measurable fun p : Vector 3 => p μ :=
    (Vector.coordCLM μ).continuous.measurable
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const ((hcoord _).add (hcoord _)))
    (by fun_prop) measurable_const

/-!

## E. Comparison with the standard boost

-/

/-- At every four-momentum `p` on the positive-energy mass shell, the Melosh rotation lies in
`SU(2)`. It is the inverse of the light-front boost at `p` times the standard boost at `p`. It
turns canonical spin into light-front spin. -/
lemma coe_massiveLightFrontBoost_inv_mul_standardBoost_mem_specialUnitaryGroup
    (hp : p ∈ Vector.massShell c m) :
    ((massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p).1 ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  (Vector.mem_comap_stabilizer_restMomentum_iff hm.ne' _).mp
    ((massiveLightFrontBoost c hm).inv_mul_mem_comap_stabilizer (standardBoost c hm)
      (by rwa [← Vector.massShell_eq_orbit_restMomentum hm]))

/-- For a four-momentum `p` on the positive-energy mass shell along the z axis, the light-front
boost is the standard boost. Here the components `p (Sum.inr 0)` and `p (Sum.inr 1)` along the x
and y axes vanish. So the Melosh rotation is the identity, and canonical and light-front spin
agree for a particle moving along the z axis. -/
lemma massiveLightFrontBoost_eq_standardBoost (hp : p ∈ Vector.massShell c m)
    (hx : p (Sum.inr 0) = 0) (hy : p (Sum.inr 1) = 0) :
    massiveLightFrontBoost c hm p = standardBoost c hm p := by
  have hpz := Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 2
  have hq : (Vector.restMomentum c m : Vector 3) = (m * c.val) • Vector.basis (Sum.inl 0) :=
    Vector.restMomentum_eq_smul_basis
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  have h := massiveLightFrontBoost_toLorentzGroup_smul_restMomentum (c := c) hm
    (A := standardBoost c hm p) (r := (√⟪p + Vector.restMomentum c m,
      p + Vector.restMomentum c m⟫ₘ)⁻¹ * (p (Sum.inl 0) + p (Sum.inr 2) + m * c.val))
    (by simp [coe_standardBoost hm hp, Vector.toHermitianMatrix_eq_of, hq, hx, hy])
    (by
      have : 0 < √⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ :=
        Real.sqrt_pos.mpr (Vector.minkowskiProduct_add_restMomentum_self_pos hm hp)
      positivity)
    (by
      simp [coe_standardBoost hm hp, Vector.toHermitianMatrix_eq_of, hq]
      left
      ring)
  rwa [(standardBoost c hm).toLorentzGroup_smul_eq
    (by rwa [← Vector.massShell_eq_orbit_restMomentum hm])] at h

/-- The matrix of the Melosh rotation at a four-momentum `p` on the positive-energy mass shell. It
is `!![p⁺ + m c, p_x - p_y I; -p_x - p_y I, p⁺ + m c]` divided by `√(2 p⁺ (p⁰ + m c))`. Here `p⁰`
is `p (Sum.inl 0)`, `p_x`, `p_y`, `p_z` are `p (Sum.inr 0)`, `p (Sum.inr 1)`, `p (Sum.inr 2)` and
`p⁺ = p⁰ + p_z` is the light-front momentum. The mass is `m` and `c` is the speed of light. -/
lemma coe_massiveLightFrontBoost_inv_mul_standardBoost (hp : p ∈ Vector.massShell c m) :
    ((massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p).1 =
      ((√(2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val)) : ℝ) : ℂ)⁻¹ •
        !![(p (Sum.inl 0) + p (Sum.inr 2) + m * c.val : ℂ), p (Sum.inr 0) - p (Sum.inr 1) * I;
          -p (Sum.inr 0) - p (Sum.inr 1) * I, p (Sum.inl 0) + p (Sum.inr 2) + m * c.val] := by
  have hpz := Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 2
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  have hsq := Vector.apply_inl_zero_sq_eq_of_mem_massShell hp
  rw [Fin.sum_univ_three] at hsq
  have hN := Vector.minkowskiProduct_add_restMomentum_self hp
  rw [Vector.timeComponent_eq_apply_inl_zero] at hN
  have hT : √(2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val)) =
      √((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) *
        √⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ := by
    rw [← Real.sqrt_mul (div_pos hpz hmc).le, hN]
    congr 1
    field_simp
  have hs2 := Real.sq_sqrt (div_pos hpz hmc).le
  have hs0 := Real.sqrt_pos.mpr (div_pos hpz hmc)
  have hN0 := Real.sqrt_pos.mpr (Vector.minkowskiProduct_add_restMomentum_self_pos hm hp)
  rw [hT, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_massiveLightFrontBoost hm hpz,
    coe_standardBoost hm hp, adjugate_fin_two_of]
  generalize √((p (Sum.inl 0) + p (Sum.inr 2)) / (m * c.val)) = s at hs2 hs0 ⊢
  generalize √⟪p + Vector.restMomentum c m, p + Vector.restMomentum c m⟫ₘ = N at hN0 ⊢
  rw [Vector.toHermitianMatrix_eq_of, Vector.restMomentum_eq_smul_basis]
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
  have hNC : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN0.ne'
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hcC : (c.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr c.pos.ne'
  have hs : (s : ℂ) ^ 2 * m * c.val = p (Sum.inl 0) + p (Sum.inr 2) := by
    rw [mul_assoc, ← ofReal_mul, ← ofReal_pow, hs2, ← ofReal_mul, div_mul_cancel₀ _ hmc.ne']
    push_cast
    ring
  have hsqC : (p (Sum.inl 0) : ℂ) ^ 2 =
      (m * c.val) ^ 2 + (p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2 + p (Sum.inr 2) ^ 2) := by
    exact_mod_cast hsq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Vector.basis_apply] <;> field_simp
  · linear_combination (p (Sum.inl 0) - p (Sum.inr 2) + m * c.val : ℂ) * hs + hsqC +
      (p (Sum.inr 1) : ℂ) ^ 2 * I_sq
  · linear_combination (-p (Sum.inr 0) + p (Sum.inr 1) * I : ℂ) * hs
  · ring

/-- The Melosh rotation at a four-momentum `p` on the positive-energy mass shell is the identity
exactly when `p` points along the z axis. That is, when its components `p (Sum.inr 0)` and
`p (Sum.inr 1)` along the x and y axes vanish. -/
lemma massiveLightFrontBoost_inv_mul_standardBoost_eq_one_iff (hp : p ∈ Vector.massShell c m) :
    (massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p = 1 ↔
      p (Sum.inr 0) = 0 ∧ p (Sum.inr 1) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h10 := congrFun (congrFun (congrArg Subtype.val h) 1) 0
    rw [coe_massiveLightFrontBoost_inv_mul_standardBoost hm hp] at h10
    have hT : 0 < √(2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos
        (Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 2))
        (add_pos (Vector.timeComponent_pos_of_mem_massShell hp) (mul_pos hm c.pos)))
    constructor
    · simpa [hT.ne'] using congrArg Complex.re h10
    · simpa [hT.ne'] using congrArg Complex.im h10
  · rw [massiveLightFrontBoost_eq_standardBoost hm hp h.1 h.2, inv_mul_cancel]


/-!

## F. The Melosh rotation about a transverse axis

-/

/-- The Melosh rotation at a four-momentum `p` on the positive-energy mass shell is a combination
of the identity and the Pauli matrices of the transverse vector `p⃗ × ẑ`. -/
lemma coe_massiveLightFrontBoost_inv_mul_standardBoost_eq_smul_sub (hp : p ∈ Vector.massShell c m) :
    ((massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p).1 =
      ((√(2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val)) : ℝ) : ℂ)⁻¹ •
        (((p (Sum.inl 0) + p (Sum.inr 2) + m * c.val : ℝ) : ℂ) • 1 -
          I • PauliMatrix.vectorMatrix ![p (Sum.inr 1), -p (Sum.inr 0), 0]) := by
  rw [coe_massiveLightFrontBoost_inv_mul_standardBoost hm hp, PauliMatrix.vectorMatrix_eq_sum,
    Fin.sum_univ_three, PauliMatrix.pauliMatrix_inr_zero, PauliMatrix.pauliMatrix_inr_one,
    PauliMatrix.pauliMatrix_inr_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq]

/-- The Melosh rotation at a four-momentum `p` on the positive-energy mass shell is a rotation
about the axis `p⃗ × ẑ`, perpendicular to the momentum and to the z axis. -/
lemma massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation
    (hp : p ∈ Vector.massShell c m) (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hpu : √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) • u = ![p (Sum.inr 1), -p (Sum.inr 0), 0]) :
    (massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p =
      axisAngleRotation u hu (2 * Real.arctan (√(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) /
        (p (Sum.inl 0) + p (Sum.inr 2) + m * c.val))) := by
  have hpz := Vector.apply_inl_zero_add_apply_inr_pos_of_mem_massShell hm.ne' hp 2
  have hsq := Vector.apply_inl_zero_sq_eq_of_mem_massShell hp
  rw [Fin.sum_univ_three] at hsq
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  have ha : 0 < p (Sum.inl 0) + p (Sum.inr 2) + m * c.val := by linarith
  have hN : 0 < 2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val) := by
    have := Vector.timeComponent_pos_of_mem_massShell hp
    rw [Vector.timeComponent_eq_apply_inl_zero] at this
    positivity
  have ht := Real.sq_sqrt (add_nonneg (sq_nonneg (p (Sum.inr 0))) (sq_nonneg (p (Sum.inr 1))))
  refine Subtype.ext ?_
  rw [coe_massiveLightFrontBoost_inv_mul_standardBoost_eq_smul_sub hm hp, coe_axisAngleRotation,
    ← hpu, PauliMatrix.vectorMatrix_smul, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arctan,
    Real.sin_arctan]
  generalize √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) = t at ht ⊢
  generalize hA : p (Sum.inl 0) + p (Sum.inr 2) + m * c.val = a at ha ⊢
  have hS : √(1 + (t / a) ^ 2) =
      √(2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val)) / a := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
    congr 1
    rw [← hA]
    field_simp
    linear_combination ht - hsq
  have hN0 := Real.sqrt_pos.mpr hN
  rw [hS]
  generalize √(2 * (p (Sum.inl 0) + p (Sum.inr 2)) * (p (Sum.inl 0) + m * c.val)) = N at hN0 ⊢
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hNC : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN0.ne'
  rw [smul_sub, smul_smul, smul_smul, smul_smul]
  congr 2
  · push_cast
    field_simp
  · push_cast
    field_simp

/-- At every four-momentum `p` on the positive-energy mass shell, the Melosh rotation is a lifted
rotation about a unit vector `u` along `p⃗ × ẑ`. -/
lemma exists_massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation
    (hp : p ∈ Vector.massShell c m) :
    ∃ (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1),
      √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) • u = ![p (Sum.inr 1), -p (Sum.inr 0), 0] ∧
      (massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p =
        axisAngleRotation u hu (2 * Real.arctan (√(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) /
          (p (Sum.inl 0) + p (Sum.inr 2) + m * c.val))) := by
  have ht := Real.sq_sqrt (add_nonneg (sq_nonneg (p (Sum.inr 0))) (sq_nonneg (p (Sum.inr 1))))
  have hpu : ∃ (u : Fin 3 → ℝ) (_ : ∑ i, u i ^ 2 = 1),
      √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) • u = ![p (Sum.inr 1), -p (Sum.inr 0), 0] := by
    by_cases h0 : √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2) = 0
    · have hxy : p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2 = 0 := by rw [← ht, h0]; ring
      have hx : p (Sum.inr 0) = 0 := by nlinarith [sq_nonneg (p (Sum.inr 1))]
      have hy : p (Sum.inr 1) = 0 := by nlinarith [sq_nonneg (p (Sum.inr 0))]
      refine ⟨![1, 0, 0], by simp [Fin.sum_univ_three], ?_⟩
      rw [h0, hx, hy, zero_smul]
      ext i
      fin_cases i <;> simp
    · refine ⟨(√(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2))⁻¹ •
        ![p (Sum.inr 1), -p (Sum.inr 0), 0], ?_,
        by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
      simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp
      linear_combination -ht
  obtain ⟨u, hu, hpu⟩ := hpu
  exact ⟨u, hu, hpu,
    massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation hm hp u hu hpu⟩

/-- The Lorentz transformation of the Melosh rotation at a four-momentum `p` on the positive-energy
mass shell leaves the axis `p⃗ × ẑ` and the time direction unchanged. -/
lemma toLorentzGroup_massiveLightFrontBoost_inv_mul_standardBoost_smul_of_apply_inr_eq
    (hp : p ∈ Vector.massShell c m) {v : Vector 3} {r : ℝ}
    (hv : ∀ i, v (Sum.inr i) = r * ![p (Sum.inr 1), -p (Sum.inr 0), 0] i) :
    toLorentzGroup ((massiveLightFrontBoost c hm p)⁻¹ * standardBoost c hm p) • v = v := by
  obtain ⟨u, hu, hpu, h⟩ := exists_massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation
    hm hp
  rw [h]
  refine toLorentzGroup_axisAngleRotation_smul_of_apply_inr_eq u hu _
    (r := r * √(p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2)) fun i => ?_
  rw [hv, ← hpu, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Lorentz.ISL2C
