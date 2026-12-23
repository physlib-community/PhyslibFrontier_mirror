/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basis
public import PhyslibFrontier.Relativity.LorentzAlgebra.ExponentialMap
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# The Pauli–Lubanski vector at a fixed four-momentum

## i. Overview

The Pauli–Lubanski vector `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ` combines the Lorentz generators `M_{νρ}`
with the four-momentum `P_σ`. Its square is a Casimir of the Poincaré algebra, and labels the spin
or helicity of a particle in Wigner's classification.

On states of a definite four-momentum `p` the momentum operators act by the numbers `p^σ`. There
the Pauli–Lubanski vector is a combination of Lorentz generators alone, with coefficients taken
from `p`. We define this combination, `lorentzAlgebra.pauliLubanski p μ`, as an element of
Physlib's Lorentz algebra, and write `W^μ` for it. In a representation of the Poincaré group, the
component `W^μ` acts on the states of momentum `p` as the image of this element.

In terms of the rotation generators `J_i` (Physlib's `rotation i`) and the boost generators `K_i`
(Physlib's `boost i`), the components are `W⁰ = p⃗ · J⃗` and `W⃗ = p⁰ J⃗ - p⃗ × K⃗`. Physlib's
generators are real matrices, so no factor `i` appears. The cross product is written out with the
cyclic indices `i + 1` and `i + 2` modulo `3`.

The key property is that every component `W^μ` annihilates `p`. So it generates Lorentz
transformations that leave `p` unchanged, that is, the little group of `p`. The components are
also orthogonal to `p` in the Minkowski metric.

At rest, `p = (m c, 0)`, the time component vanishes and `W⃗ = m c J⃗`. So up to the factor `m c`
the Pauli–Lubanski vector is the angular momentum of the particle at rest, its spin. Its
components obey the rotation algebra, the Lie algebra of the massive little group. They
exponentiate to the rotations about the coordinate axes, lifted to `SU(2)` by
`Lorentz.SL2C.rotationAxis`.

Spatial indices run over `0, 1, 2` for the `x`, `y` and `z` axes, as in the code. For a massless
four-momentum of energy `E` along the `z` axis, the time component and the `z` component are both
`(E / c) J₂`, with `c` the speed of light. This is the generator of rotations about the direction
of motion, whose eigenvalues give the helicity. The two transverse components, along `x` and `y`,
are `(E / c) (J₀ + K₁)` and `(E / c) (J₁ - K₀)`. They commute with each other and are rotated into
each other by `W⁰`. They generate the null rotations, and together with `W⁰` they
form the Lie algebra of the Euclidean group of the plane, the massless little group.

The massless little group is defined in `SL(2, ℂ)`, through the axial rotations
(`Lorentz.Vector.axialRotation`) and the null rotations (`Lorentz.Vector.nullRotation`). These
generators exponentiate to the Lorentz images of its elements. The time component, with the
parameter `t`, generates the rotation by the angle `t E / c` about the direction of motion. Its
lift is the axial rotation of the phase `exp(i t E / (2 c))`. Write `W_x` and `W_y` for the `x`
and `y` components. The null rotation by a complex number `z` lifts
`exp((c / E) (-z.im W_x + z.re W_y))`. These combinations cube to zero, so their exponentials
have only three terms.

## ii. Key results

- `lorentzAlgebra.pauliLubanski` : the Pauli–Lubanski vector at a fixed four-momentum, as Lorentz
  generators.
- `lorentzAlgebra.pauliLubanski_mulVec_eq_zero` : each component annihilates the four-momentum.
- `lorentzAlgebra.exp_smul_pauliLubanski_mem_stabilizer` : each component generates
  transformations in the little group of the four-momentum.
- `lorentzAlgebra.sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero` : the Pauli–Lubanski vector is
  orthogonal to the four-momentum.
- `lorentzAlgebra.pauliLubanski_restMomentum_inr` : at rest, the Pauli–Lubanski vector is `m c`
  times the rotation generators.
- `lorentzAlgebra.lie_pauliLubanski_restMomentum` : at rest its components obey the rotation
  algebra.
- `lorentzAlgebra.exp_smul_pauliLubanski_restMomentum_inr` : at rest its components generate the
  spin rotations about the coordinate axes.
- `lorentzAlgebra.pauliLubanski_masslessMomentum_inl` : for a massless four-momentum along `z`,
  the time component generates rotations about the direction of motion.
- `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inr_zero_inr_one_eq_zero`,
  `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inl_inr_zero`,
  `lorentzAlgebra.lie_pauliLubanski_masslessMomentum_inl_inr_one` : the massless components obey
  the Lie algebra of the Euclidean group of the plane.
- `lorentzAlgebra.exp_smul_pauliLubanski_masslessMomentum_inl` : the time component generates
  the axial rotations.
- `lorentzAlgebra.exp_smul_add_smul_pauliLubanski_masslessMomentum` : the transverse components
  generate the null rotations.

## iii. Table of contents

- A. The Pauli–Lubanski vector
- B. Linearity in the four-momentum
- C. Generators of the little group
- D. The Pauli–Lubanski vector at rest
- E. The Pauli–Lubanski vector of a massless particle
- F. The massless little group generated by the Pauli–Lubanski vector

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Pauli–Lubanski vector).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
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

## A. The Pauli–Lubanski vector

-/

/-- The Pauli–Lubanski vector on states of a fixed four-momentum `p`, as Lorentz generators.
Its time component is `p⃗ · J⃗` and its spatial part is `p⁰ J⃗ - p⃗ × K⃗`, with `J_i` the rotation
generator `rotation i` and `K_i` the boost generator `boost i`. The cross product is written out
with the cyclic indices `i + 1` and `i + 2` modulo `3`. Its sign is the one for which every
component annihilates `p` (`pauliLubanski_mulVec_eq_zero`). -/
noncomputable def pauliLubanski (p : Lorentz.Vector 3) : Fin 1 ⊕ Fin 3 → lorentzAlgebra
  | Sum.inl _ => ∑ i, p (Sum.inr i) • rotation i
  | Sum.inr i => p (Sum.inl 0) • rotation i - p (Sum.inr (i + 1)) • boost (i + 2) +
      p (Sum.inr (i + 2)) • boost (i + 1)

/-- The time component of the Pauli–Lubanski vector is `p⃗ · J⃗`, the angular momentum along the
momentum. -/
lemma pauliLubanski_inl (p : Lorentz.Vector 3) (μ : Fin 1) :
    pauliLubanski p (Sum.inl μ) = ∑ i, p (Sum.inr i) • rotation i := rfl

/-- The spatial components of the Pauli–Lubanski vector are `p⁰ J⃗ - p⃗ × K⃗`. -/
lemma pauliLubanski_inr (p : Lorentz.Vector 3) (i : Fin 3) :
    pauliLubanski p (Sum.inr i) = p (Sum.inl 0) • rotation i -
      p (Sum.inr (i + 1)) • boost (i + 2) + p (Sum.inr (i + 2)) • boost (i + 1) := rfl

/-!

## B. Linearity in the four-momentum

-/

/-- The Pauli–Lubanski vector is additive in the four-momentum. -/
lemma pauliLubanski_add (p q : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (p + q) μ = pauliLubanski p μ + pauliLubanski q μ := by
  rcases μ with μ | i
  · simp only [pauliLubanski_inl, Lorentz.Vector.apply_add, _root_.add_smul, Finset.sum_add_distrib]
  · simp only [pauliLubanski_inr, Lorentz.Vector.apply_add, _root_.add_smul]
    abel

/-- Rescaling the four-momentum rescales the Pauli–Lubanski vector by the same factor. -/
lemma pauliLubanski_smul (a : ℝ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (a • p) μ = a • pauliLubanski p μ := by
  rcases μ with μ | i
  · simp only [pauliLubanski_inl, Lorentz.Vector.apply_smul, Finset.smul_sum, smul_smul]
  · simp only [pauliLubanski_inr, Lorentz.Vector.apply_smul]
    module

/-!

## C. Generators of the little group

-/

/-- Each component of the Pauli–Lubanski vector annihilates the four-momentum. So it is a generator
of the little group of the four-momentum. -/
lemma pauliLubanski_mulVec_eq_zero (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski p μ).1 *ᵥ p.val = 0 := by
  ext ν
  fin_cases μ <;> fin_cases ν <;>
    simp [pauliLubanski_inl, pauliLubanski_inr, mulVec, dotProduct, Fin.sum_univ_three,
      rotation_val, boost_val, rotationGenerator, boostGenerator] <;> ring

/-- The finite Lorentz transformation generated by a component of the Pauli–Lubanski vector, for
any value `t` of its parameter, leaves the four-momentum unchanged: it lies in the little group of
the four-momentum. -/
lemma exp_smul_pauliLubanski_mem_stabilizer (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) (t : ℝ) :
    (⟨⟨NormedSpace.exp (t • pauliLubanski p μ).1, exp_mem_lorentzGroup _⟩,
      exp_mem_restricted_lorentzGroup _⟩ : LorentzGroup.restricted 3) ∈
      MulAction.stabilizer (LorentzGroup.restricted 3) p :=
  exp_mem_stabilizer_of_mulVec_eq_zero _ <| by
    rw [SetLike.val_smul, Matrix.smul_mulVec, pauliLubanski_mulVec_eq_zero, _root_.smul_zero]

/-- The Pauli–Lubanski vector is orthogonal to the four-momentum in the Minkowski metric:
`p⁰ W⁰ - p⃗ · W⃗ = 0`. Here the diagonal entries of the Minkowski matrix supply the signs. -/
lemma sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero (p : Lorentz.Vector 3) :
    ∑ μ, (minkowskiMatrix μ μ * p μ) • pauliLubanski p μ = 0 := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, pauliLubanski_inl,
    pauliLubanski_inr, Fin.default_eq_zero, Fin.isValue]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  module

/-!

## D. The Pauli–Lubanski vector at rest

-/

variable {c : SpeedOfLight} {m E : ℝ}

/-- For a particle at rest the time component of the Pauli–Lubanski vector vanishes. -/
@[simp]
lemma pauliLubanski_restMomentum_inl (μ : Fin 1) :
    pauliLubanski (restMomentum c m) (Sum.inl μ) = 0 := by
  simp [pauliLubanski_inl, restMomentum_eq_smul_basis]

/-- For a particle at rest the spatial Pauli–Lubanski vector is the rotation generator times the
product of the mass and the speed of light: up to this factor it is the spin of the particle. -/
@[simp]
lemma pauliLubanski_restMomentum_inr (i : Fin 3) :
    pauliLubanski (restMomentum c m) (Sum.inr i) = (m * c.val) • rotation i := by
  simp [pauliLubanski_inr, restMomentum_eq_smul_basis]

/-- For a particle of mass `m` at rest the spatial components `W^i` of the Pauli–Lubanski vector
obey the rotation algebra, scaled by the product of the mass and the speed of light `c`:
`⁅W^i, W^{i + 1}⁆ = m c W^{i + 2}`, indices modulo `3`. -/
lemma lie_pauliLubanski_restMomentum (i : Fin 3) :
    ⁅pauliLubanski (restMomentum c m) (Sum.inr i),
      pauliLubanski (restMomentum c m) (Sum.inr (i + 1))⁆ =
      (m * c.val) • pauliLubanski (restMomentum c m) (Sum.inr (i + 2)) := by
  simp only [pauliLubanski_restMomentum_inr, smul_lie, lie_smul, lie_rotation_rotation, smul_smul]

open Lorentz.SL2C in
/-- For a particle of mass `m` at rest, the spatial component `W^i` of the Pauli–Lubanski vector
generates the spin rotations about the axis `i`. With `c` the speed of light, `exp(t W^i)` is the
rotation by the angle `t m c` about that axis. It is lifted by `Lorentz.SL2C.rotationAxis`, an
element of `SU(2)`. This is the massive counterpart of the massless exponentials in section F. -/
lemma exp_smul_pauliLubanski_restMomentum_inr (t : ℝ) (i : Fin 3) :
    NormedSpace.exp (t • pauliLubanski (restMomentum c m) (Sum.inr i)).1 =
      (toLorentzGroup (rotationAxis i (t * (m * c.val)))).1 := by
  rw [pauliLubanski_restMomentum_inr, smul_smul, toLorentzGroup_rotationAxis]

/-!

## E. The Pauli–Lubanski vector of a massless particle

-/

/-- For a massless particle of energy `E` moving along the `z` axis, the time component of the
Pauli–Lubanski vector is the energy divided by the speed of light `c`, times the generator of
rotations about the direction of motion. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inl (μ : Fin 1) :
    pauliLubanski (masslessMomentum c E 2) (Sum.inl μ) = (E / c.val) • rotation 2 := by
  simp [pauliLubanski_inl]

/-- For a massless particle moving along the `z` axis, the `z` component of the Pauli–Lubanski
vector equals its time component, just as for the four-momentum. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_two :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 2) = (E / c.val) • rotation 2 := by
  simp [pauliLubanski_inr, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]

/-- For a massless particle of energy `E` moving along the `z` axis, the `x` component of the
Pauli–Lubanski vector is `E / c` times `J₀ + K₁`, with `c` the speed of light. This generates null
rotations. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_zero :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) =
      (E / c.val) • (rotation 0 + boost 1) := by
  simp [pauliLubanski_inr, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]

/-- For a massless particle of energy `E` moving along the `z` axis, the `y` component of the
Pauli–Lubanski vector is `E / c` times `J₁ - K₀`, with `c` the speed of light. This is the other
generator of null rotations. -/
@[simp]
lemma pauliLubanski_masslessMomentum_inr_one :
    pauliLubanski (masslessMomentum c E 2) (Sum.inr 1) =
      (E / c.val) • (rotation 1 - boost 0) := by
  simp [pauliLubanski_inr, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    _root_.smul_sub]

/-- For a massless particle moving along the `z` axis, the two transverse components of the
Pauli–Lubanski vector commute: null rotations commute with each other. -/
lemma lie_pauliLubanski_masslessMomentum_inr_zero_inr_one_eq_zero :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inr 0),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)⁆ = 0 := by
  rw [pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one]
  apply Subtype.ext
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotation_val, boost_val,
      rotationGenerator, boostGenerator]

/-- For a massless particle moving along the `z` axis, the time component of the Pauli–Lubanski
vector rotates the `x` component into the `y` component, with the factor `E / c` of the energy
over the speed of light. -/
lemma lie_pauliLubanski_masslessMomentum_inl_inr_zero (μ : Fin 1) :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inl μ),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)⁆ =
      (E / c.val) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1) := by
  rw [pauliLubanski_masslessMomentum_inl, pauliLubanski_masslessMomentum_inr_zero,
    pauliLubanski_masslessMomentum_inr_one]
  apply Subtype.ext
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotation_val, boost_val,
      rotationGenerator, boostGenerator]

/-- For a massless particle moving along the `z` axis, the time component of the Pauli–Lubanski
vector rotates the `y` component into minus the `x` component, with the factor `E / c` of the
energy over the speed of light. -/
lemma lie_pauliLubanski_masslessMomentum_inl_inr_one (μ : Fin 1) :
    ⁅pauliLubanski (masslessMomentum c E 2) (Sum.inl μ),
      pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)⁆ =
      -((E / c.val) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0)) := by
  rw [pauliLubanski_masslessMomentum_inl, pauliLubanski_masslessMomentum_inr_zero,
    pauliLubanski_masslessMomentum_inr_one]
  apply Subtype.ext
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotation_val, boost_val,
      rotationGenerator, boostGenerator]

/-!

## F. The massless little group generated by the Pauli–Lubanski vector

-/

open Lorentz.SL2C

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, the time component of
the Pauli–Lubanski vector generates the axial rotations. Write `W⁰` for it and `c` for the speed
of light. Then `exp(t W⁰)` is the rotation by the angle `t E / c` about the direction of motion.
It is lifted by the axial rotation of the phase `exp(i t E / (2 c))`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inl (hE : E ≠ 0) (t : ℝ) (μ : Fin 1) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inl μ)).1 =
      (toLorentzGroup (axialRotation c hE (Circle.exp (t * E / c.val / 2))).1).1 := by
  rw [toLorentzGroup_axialRotation_circleExp, pauliLubanski_masslessMomentum_inl, smul_smul,
    mul_div_assoc]

/-- For a massless particle moving along the `z` axis, every combination of the two transverse
components of the Pauli–Lubanski vector cubes to zero. So the exponential series of a generator
of null rotations stops after the quadratic term. -/
lemma val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero (a b : ℝ) :
    (a • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      b • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 ^ 3 = 0 := by
  rw [pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator,
      boostGenerator] <;> ring

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, the transverse
components of the Pauli–Lubanski vector generate the null rotations. Write `W_x` and `W_y` for
the `x` and `y` components, and `c` for the speed of light. The null rotation by the complex
number `z` lifts `exp((c / E) (-z.im W_x + z.re W_y))`. So the transverse Pauli–Lubanski
components generate the translations in the Euclidean group of the plane. -/
lemma exp_smul_add_smul_pauliLubanski_masslessMomentum (hE : E ≠ 0) (z : ℂ) :
    NormedSpace.exp ((c.val / E) • ((-z.im) • pauliLubanski (masslessMomentum c E 2) (Sum.inr 0) +
      z.re • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1))).1 =
      (toLorentzGroup (nullRotation c hE z).1).1 := by
  have hexp (A : lorentzAlgebra) (hA : A.1 ^ 3 = 0) :
      NormedSpace.exp A.1 = 1 + A.1 + (2⁻¹ : ℝ) • A.1 ^ 2 := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) A.1, tsum_eq_sum (s := Finset.range 3)]
    · simp [Finset.sum_range_succ, Nat.factorial]
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      rw [← Nat.add_sub_cancel' hn, pow_add, hA, zero_mul, _root_.smul_zero]
  have hc (x : ℝ) : c.val / E * x * (E / c.val) = x := by
    have := c.val_pos.ne'
    field_simp
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [_root_.smul_add, smul_smul, smul_smul,
    hexp _ (val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero _ _),
    pauliLubanski_masslessMomentum_inr_zero, pauliLubanski_masslessMomentum_inr_one, smul_smul,
    smul_smul, hc, hc, toLorentzGroup_nullRotation]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator,
      boostGenerator, hz] <;> ring

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, write `W_x` for the
`x` component of the Pauli–Lubanski vector and `c` for the speed of light. Then `exp(t W_x)` is
lifted by the null rotation by the imaginary number `-i t E / c`. -/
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

/-- For a massless particle of nonzero energy `E` moving along the `z` axis, write `W_y` for the
`y` component of the Pauli–Lubanski vector and `c` for the speed of light. Then `exp(t W_y)` is
lifted by the null rotation by the real number `t E / c`. -/
lemma exp_smul_pauliLubanski_masslessMomentum_inr_one (hE : E ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • pauliLubanski (masslessMomentum c E 2) (Sum.inr 1)).1 =
      (toLorentzGroup (nullRotation c hE ((t * E / c.val : ℝ) : ℂ)).1).1 := by
  have ht : c.val / E * (t * E / c.val) = t := by
    have := c.val_pos.ne'
    field_simp
  rw [← exp_smul_add_smul_pauliLubanski_masslessMomentum hE, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_smul, zero_add, smul_smul, ht]

end lorentzAlgebra
