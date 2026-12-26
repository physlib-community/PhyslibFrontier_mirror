/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
/-!

# The Pauli–Lubanski vector of a massless particle

## i. Overview

Take a massless particle of energy `E` moving along the `z` axis, and write `c` for the speed of
light. Spatial indices run over `0, 1, 2` for the `x`, `y` and `z` axes. Write `J_i` for the
rotation generator `rotation i` and `K_i` for the boost generator `boost i`. The time component and
the `z` component of the Pauli–Lubanski vector are both `(E / c) J₂`, and `J₂` generates the
rotations about the direction of motion.

The generator `J₂` gives the helicity once it acts on spin states. These carry a representation `ρ`
of the Lorentz algebra. Physlib's generators are real, so the operator on the spin states is the
imaginary unit times `ρ` of the time component. It multiplies a state of helicity `h` by
`h * (E / c)`, as in `lorentzAlgebra.HasHelicity`.

The `x` component `W_x` is `(E / c) (J₀ + K₁)` and the `y` component `W_y` is `(E / c) (J₁ - K₀)`.
They commute with each other, and the time component rotates them into each other. For nonzero
energy the components span the Lie algebra of the massless little group, the Euclidean group of the
plane.

The massless little group is defined in `SL(2, ℂ)` by the axial rotations
(`Lorentz.Vector.axialRotation`) and the null rotations (`Lorentz.Vector.nullRotation`). Physlib's
homomorphism `Lorentz.SL2C.toLorentzGroup` maps `SL(2, ℂ)` to the Lorentz group. We show that the
components of the Pauli–Lubanski vector generate the images of these elements under it. The time
component generates the axial rotations. The exponential of `(c / E) (-z.im W_x + z.re W_y)` gives
the null rotation by the complex number `z`.

## ii. Key results

- `lorentzAlgebra.pauliLubanski_masslessMomentum_inl` : the time component generates rotations
  about the direction of motion.
- `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inr_zero_inr_one_eq_zero`,
  `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inl_inr_zero`,
  `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inl_inr_one` : the components obey the Lie
  algebra of the Euclidean group of the plane.
- `lorentzAlgebra.exp_smul_pauliLubanski_masslessMomentum_inl` : the time component generates
  the axial rotations.
- `lorentzAlgebra.val_smul_add_smul_pauliLubanski_masslessMomentum_sq_eq_smul_vecMulVec` : the
  square of a transverse generator maps every four-vector to a multiple of the four-momentum.
- `lorentzAlgebra.exp_smul_add_smul_pauliLubanski_masslessMomentum` : the transverse components
  generate the null rotations.

## iii. Table of contents

- A. The components and their brackets
- B. The massless little group

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 193 (the little group of a null four-momentum is isomorphic to
  the two-dimensional Euclidean group).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2 (the little groups of massive and massless momenta, and the generators
  of the massless little group as the Lie algebra of the Euclidean group).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Little group (the components in
  terms of rotation and boost generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Little_group>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public section

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

open Matrix

namespace lorentzAlgebra

open Lorentz.Vector

/-!

## A. The components and their brackets

-/

variable {c : SpeedOfLight} {E : ℝ}

/-- For a massless particle of energy `E` moving along the `z` axis, the time component of the
Pauli–Lubanski vector is `E / c` times the generator of rotations about the direction of motion,
with `c` the speed of light. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inl (μ : Fin 1) :
    pauliLubanski (masslessMomentum c E 2) (Sum.inl μ) = (E / c.val) • rotation 2 := by
  simp [pauliLubanski_inl]

/-- For a massless particle moving along the `z` axis, the `z` component of the Pauli–Lubanski
vector equals its time component, just as for the four-momentum. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_two :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 2) = (E / c.val) • rotation 2 := by
  simp [pauliLubanski_inr]

/-- For a massless particle of energy `E` moving along the `z` axis, the `x` component of the
Pauli–Lubanski vector is `E / c` times the generator `rotation 0 + boost 1` of null rotations, with
`c` the speed of light. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_zero :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) =
      (E / c.val) • (rotation 0 + boost 1) := by
  simp [pauliLubanski_inr]

/-- For a massless particle of energy `E` moving along the `z` axis, the `y` component of the
Pauli–Lubanski vector is `E / c` times the generator `rotation 1 - boost 0` of null rotations, with
`c` the speed of light. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_one :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 1) =
      (E / c.val) • (rotation 1 - boost 0) := by
  simp [pauliLubanski_inr, _root_.smul_sub]

/-- For a massless particle moving along the `z` axis, the two transverse components of the
Pauli–Lubanski vector commute. -/
lemma lie_pauliLubanski_masslessMomentum_inr_zero_inr_one_eq_zero :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inr 0),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)⁆ = 0 := by
  rw [pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one]
  have h₁ : ⁅rotation 0, rotation 1⁆ = rotation 2 := lie_rotation_rotation 0
  have h₂ : ⁅boost 0, boost 1⁆ = -rotation 2 := lie_boost_boost 0
  simp [← lie_skew (boost 1), h₁, h₂, lie_rotation_boost_self]

/-- For a massless particle of energy `E` moving along the `z` axis, the time component of the
Pauli–Lubanski vector rotates the `x` component into `E / c` times the `y` component, with `c` the
speed of light. -/
lemma lie_pauliLubanski_masslessMomentum_inl_inr_zero (μ : Fin 1) :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inl μ),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)⁆ =
      (E / c.val) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1) := by
  rw [pauliLubanski_masslessMomentum_inl, pauliLubanski_masslessMomentum_inr_zero,
    pauliLubanski_masslessMomentum_inr_one]
  have h₁ : ⁅rotation 2, rotation 0⁆ = rotation 1 := lie_rotation_rotation 2
  have h₂ : ⁅rotation 2, boost 1⁆ = -boost 0 := lie_rotation_boost_add_two 2
  simp [h₁, h₂, sub_eq_add_neg]

/-- For a massless particle of energy `E` moving along the `z` axis, the time component of the
Pauli–Lubanski vector rotates the `y` component into `-E / c` times the `x` component, with `c` the
speed of light. -/
lemma lie_pauliLubanski_masslessMomentum_inl_inr_one (μ : Fin 1) :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inl μ),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)⁆ =
      -((E / c.val) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)) := by
  rw [pauliLubanski_masslessMomentum_inl, pauliLubanski_masslessMomentum_inr_zero,
    pauliLubanski_masslessMomentum_inr_one]
  have h₁ : ⁅rotation 2, rotation 1⁆ = -rotation 0 := by
    rw [← lie_skew]
    exact congrArg _ (lie_rotation_rotation 1)
  have h₂ : ⁅rotation 2, boost 0⁆ = boost 1 := lie_rotation_boost_succ 2
  simp [h₁, h₂, sub_eq_add_neg, add_comm]

/-!

## B. The massless little group

-/

open Lorentz.SL2C

/-- Take a massless particle of nonzero energy `E` moving along the `z` axis. Write `W⁰` for the
time component of its Pauli–Lubanski vector, and `c` for the speed of light. For real `t`, the
exponential of `t • W⁰` is the Lorentz transformation that `toLorentzGroup` gives for the axial
rotation by the phase `Circle.exp (t * E / c.val / 2)`. This is the rotation through the angle
`t * E / c.val` about the direction of motion. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inl (hE : E ≠ 0) (t : ℝ) (μ : Fin 1) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inl μ)).1 =
      (toLorentzGroup (axialRotation c hE (Circle.exp (t * E / c.val / 2))).1).1 := by
  rw [toLorentzGroup_axialRotation_circleExp, pauliLubanski_masslessMomentum_inl, smul_smul,
    mul_div_assoc]

/-- Let `p` be the four-momentum `masslessMomentum c E 2` of a massless particle of energy `E`
moving along the `z` axis. Add `a` times the `x` component of its Pauli–Lubanski vector to `b` times
the `y` component. The square of this generator is `a ^ 2 + b ^ 2` times the matrix
`vecMulVec p.val (minkowskiMatrix *ᵥ p.val)`. So it sends a four-vector `v` to the multiple
`(a ^ 2 + b ^ 2) * ⟪p, v⟫ₘ` of `p`. -/
lemma val_smul_add_smul_pauliLubanski_masslessMomentum_sq_eq_smul_vecMulVec (a b : ℝ) :
    (a • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      b • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 ^ 2 =
      (a ^ 2 + b ^ 2) • vecMulVec (masslessMomentum c E (2 : Fin 3)).val
        (minkowskiMatrix *ᵥ (masslessMomentum c E (2 : Fin 3)).val) := by
  rw [pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator,
      boostGenerator, vecMulVec_apply, mulVec, dotProduct] <;> ring

/-- For a massless particle moving along the `z` axis, every combination of the two transverse
components of the Pauli–Lubanski vector cubes to zero. -/
lemma val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero (a b : ℝ) :
    (a • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      b • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 ^ 3 = 0 := by
  rw [pow_succ', val_smul_add_smul_pauliLubanski_masslessMomentum_sq_eq_smul_vecMulVec]
  simp only [Matrix.mul_smul, mul_vecMulVec, AddMemClass.coe_add, SetLike.val_smul, add_mulVec,
    Matrix.smul_mulVec, pauliLubanski_mulVec_eq_zero, _root_.smul_zero, add_zero, zero_vecMulVec]

/-- Take a massless particle of nonzero energy `E` moving along the `z` axis. Write `W_x` and `W_y`
for the `x` and `y` components of its Pauli–Lubanski vector, and `c` for the speed of light. The
exponential of `(c.val / E) • (-z.im • W_x + z.re • W_y)` is the Lorentz transformation that
`toLorentzGroup` gives for the null rotation by the complex number `z`. -/
lemma exp_smul_add_smul_pauliLubanski_masslessMomentum (hE : E ≠ 0) (z : ℂ) :
    NormedSpace.exp ((c.val / E) • ((-z.im) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      z.re • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1))).1 =
      (toLorentzGroup (nullRotation c hE z).1).1 := by
  have hc0 := c.val_pos.ne'
  have hc (x : ℝ) : c.val / E * x * (E / c.val) = x := by field_simp
  have hsum : (c.val / E * -z.im) ^ 2 + (c.val / E * z.re) ^ 2 = (c.val / E) ^ 2 * ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [_root_.smul_add, smul_smul, smul_smul,
    NormedSpace.exp_eq_sum_of_pow_eq_zero ℝ
      (val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero _ _),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    val_smul_add_smul_pauliLubanski_masslessMomentum_sq_eq_smul_vecMulVec, hsum,
    pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one, smul_smul,
    smul_smul, hc, hc, toLorentzGroup_nullRotation]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGenerator, boostGenerator, vecMulVec_apply, mulVec, dotProduct,
      Fintype.sum_sum_type] <;> field_simp
  ring

/-- Take a massless particle of nonzero energy `E` moving along the `z` axis. Write `W_x` for the
`x` component of its Pauli–Lubanski vector, and `c` for the speed of light. For real `t`, the
exponential of `t • W_x` is the Lorentz transformation that `toLorentzGroup` gives for the null
rotation by the imaginary number `-(t * E / c.val) * Complex.I`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inr_zero (hE : E ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)).1 =
      (toLorentzGroup (nullRotation c hE (-((t * E / c.val : ℝ) : ℂ) * Complex.I)).1).1 := by
  have hre : (-((t * E / c.val : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  have him : (-((t * E / c.val : ℝ) : ℂ) * Complex.I).im = -(t * E / c.val) := by simp
  have ht : c.val / E * (t * E / c.val) = t := by
    have := c.val_pos.ne'
    field_simp
  rw [← exp_smul_add_smul_pauliLubanski_masslessMomentum hE, hre, him, neg_neg, zero_smul,
    add_zero, smul_smul, ht]

/-- Take a massless particle of nonzero energy `E` moving along the `z` axis. Write `W_y` for the
`y` component of its Pauli–Lubanski vector, and `c` for the speed of light. For real `t`, the
exponential of `t • W_y` is the Lorentz transformation that `toLorentzGroup` gives for the null
rotation by the real number `t * E / c.val`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inr_one (hE : E ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 =
      (toLorentzGroup (nullRotation c hE ((t * E / c.val : ℝ) : ℂ)).1).1 := by
  have ht : c.val / E * (t * E / c.val) = t := by
    have := c.val_pos.ne'
    field_simp
  rw [← exp_smul_add_smul_pauliLubanski_masslessMomentum hE, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_smul, zero_add, smul_smul, ht]

end lorentzAlgebra
