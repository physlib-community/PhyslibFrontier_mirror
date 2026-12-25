/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.RepresentationTheory.Intertwining
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
/-!

# The continuous-spin representations of the massless little group

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` is the
double cover of the Euclidean group `ISO(2)` of the plane transverse to the motion
(`Lorentz.Vector.masslessLittleGroupEquiv`). The null rotations are labelled by a complex number
`z` (`Lorentz.Vector.nullRotation`). They play the role of the translations of this plane. The
axial rotations are labelled by a phase `w` on the unit circle (`Lorentz.Vector.axialRotation`).
They lift the rotations about the direction of motion, and rotate the plane by `w ^ 2`.

In the helicity representations (`Lorentz.Vector.helicityRepresentation`) the null rotations act
trivially. In this module we define Wigner's continuous-spin representations, also called
infinite-spin representations. In them the null rotations do not act trivially. A state is a
function on a circle of radius `μ` in the transverse plane. We write its points as `μ u`, with `u`
on the unit circle. So a state is a function `f : Circle → ℂ` of the direction `u`.

- The null rotation by `z` multiplies the state at `u` by the plane-wave phase
  `exp(i μ Re(u⁻¹ z))`. Since `u⁻¹` is the complex conjugate of `u`, `Re(u⁻¹ z)` is the scalar
  product of `u` and `z` as vectors of the plane.
- The axial rotation of phase `w` rotates the circle by `w ^ 2`: the new state at `u` is the old
  one at `w⁻¹ ^ 2 * u`. It also multiplies by `w ^ n`, for a fixed integer `n`.

The lifted rotation by `2 π` about the direction of motion is the axial rotation of phase `-1`. It
acts by `(-1) ^ n`. So even `n` gives a single-valued representation. This is a representation of
the little group of the Lorentz group itself. Odd `n` gives a double-valued one. Raising `n` by two
gives an equivalent representation: multiplying every state by `u` intertwines the two. So for
each radius there are two continuous-spin representations, as Wigner found.

For a nonzero radius only the trivial null rotation acts trivially. This is what separates
continuous spin from helicity. At zero radius the null rotations act trivially, and the state
`u ↦ u ^ k` transforms in the helicity representation for `n - 2 k`. So the zero-radius limit is
a tower of all helicities that differ from `-n / 2` by an integer.

The state space here is all functions on the circle, with no measure. The representations keep
the modulus of a state, up to the rotation of the circle. Section E takes a measure `ν` on the
circle that is unchanged by rotations, such as the length of arcs. Then the representations keep
the `Lᵖ` norm of every state, and send square-integrable states to square-integrable ones. So they
act on the Hilbert space of square-integrable states
(`Lorentz.Vector.continuousSpinL2Representation`). Inducing them to the cover of the Poincaré
group, with `Lorentz.ISL2C.inducedRepresentation`, gives the one-particle states of a
continuous-spin particle.

## ii. Key results

- `Lorentz.Vector.continuousSpinRepresentation` : the continuous-spin representation of the lifted
  massless little group, for a radius `μ` and an integer `n`, on the functions on the circle.
- `Lorentz.Vector.continuousSpinRepresentation_nullRotation` : the null rotation by `z` acts by the
  phase `exp(i μ Re(u⁻¹ z))`.
- `Lorentz.Vector.continuousSpinRepresentation_axialRotation_circleExp` : the lifted rotation by
  the angle `θ` about the direction of motion rotates the circle by `θ`, with the phase
  `exp(i n θ / 2)`.
- `Lorentz.Vector.continuousSpinRepresentation_axialRotation_neg_one` : the lifted rotation by
  `2 π` acts by `(-1) ^ n`.
- `Lorentz.Vector.continuousSpinRepresentation_nullRotation_eq_one_iff` : for a nonzero radius,
  only the trivial null rotation acts trivially.
- `Lorentz.Vector.continuousSpinRepresentation_zero_apply_zpow` : at zero radius, the state
  `u ↦ u ^ k` transforms in the helicity representation for `n - 2 k`.
- `Lorentz.Vector.norm_continuousSpinRepresentation_apply` : the modulus of a state is kept, up to
  the rotation of the circle.
- `Lorentz.Vector.continuousSpinRepresentation_add_two_apply_mul` : multiplying the states by `u`
  intertwines the representations for `n` and `n + 2`.
- `Lorentz.Vector.continuousSpinRepresentationEquiv` : the equivalence for any even shift of
  the integer label.
- `Lorentz.Vector.nonempty_continuousSpinRepresentation_equiv_iff` : at fixed radius, two
  representations are equivalent exactly when their labels have the same parity.
- `Lorentz.Vector.eLpNorm_continuousSpinRepresentation` : for a rotation-invariant measure on the
  circle, the representations keep the `Lᵖ` norm of every state.
- `Lorentz.Vector.memLp_continuousSpinRepresentation` : they send square-integrable states to
  square-integrable ones.

## iii. Table of contents

- A. The continuous-spin representations
- B. The null rotations and the axial rotations
- C. Continuous spin and helicity
- D. Unitarity and the two continuous-spin representations
- E. Square-integrable states

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, the circle of radius `μ` for infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5, the list before section 5.1, the single- and double-valued infinite-spin
  representations in four dimensions.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, p. 198. When the translations of the Euclidean group do not act
  trivially, the massless representations of positive energy are labelled by a positive number.
  It plays the role of the radius `μ` of this module. For each value there is one single-valued
  and one double-valued representation.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/198>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The continuous-spin representations

-/

/-- The continuous-spin representation of the lifted little group of a massless particle with
nonzero energy `E` moving along the z axis, with `c` the speed of light. A state is a function of
the direction `u` on the circle of radius `μ` in the transverse plane. Through
`Lorentz.Vector.masslessLittleGroupEquiv`, an element `x` of the semidirect product is the null
rotation by `x.left` after the axial rotation of phase `x.right`. It sends the state `f` to the
state `u ↦ x.right ^ n * exp(i μ Re(u⁻¹ x.left)) * f (x.right⁻¹ ^ 2 * u)`. The integer `n` decides
whether the lifted rotation by `2 π` acts by `1` or by `-1`. The circle of radius `μ` is that of
Bekaert and Boulanger, section 3.3. -/
noncomputable def continuousSpinRepresentation (c : SpeedOfLight) (hE : E ≠ 0) (μ : ℝ) (n : ℤ) :
    Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) (Circle → ℂ) :=
  MonoidHom.comp (N := Multiplicative ℂ ⋊[axialRotationAction] Circle)
    { toFun x :=
        { toFun f u :=
            ((x.right ^ n * Circle.exp (μ * (((u⁻¹ : Circle) : ℂ) * x.left.toAdd).re) : Circle) :
              ℂ) * f (x.right⁻¹ ^ 2 * u)
          map_add' f g := by
            ext u
            simp [mul_add]
          map_smul' a f := by
            ext u
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_one' := by
        ext f u
        simp
      map_mul' x y := by
        ext f u
        simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, toAdd_mul,
          axialRotationAction_apply, toAdd_ofAdd, LinearMap.coe_mk, AddHom.coe_mk,
          mul_apply_eq_comp]
        have h1 : (x.right * y.right)⁻¹ ^ 2 * u = y.right⁻¹ ^ 2 * (x.right⁻¹ ^ 2 * u) := by
          rw [mul_inv, mul_pow, mul_comm (x.right⁻¹ ^ 2), mul_assoc]
        have h2 : (x.right⁻¹ ^ 2 * u)⁻¹ = x.right ^ 2 * u⁻¹ := by
          rw [mul_inv, inv_pow, inv_inv]
        rw [h1, h2]
        simp only [Circle.coe_mul, Circle.coe_pow, mul_zpow, mul_add, Complex.add_re,
          Circle.exp_add, mul_left_comm ((u⁻¹ : Circle) : ℂ), ← mul_assoc]
        ring }
    (masslessLittleGroupEquiv c hE).symm.toMonoidHom

/-- A little-group element acts in the continuous-spin representation through its helicity phase
`w` and its lower-left matrix entry `A.1.1 1 0`. The new state at the direction `u` is
`w ^ n * exp(i μ Re(u⁻¹ (A.1.1 1 0 * w)))` times the old state at `w⁻¹ ^ 2 * u`. -/
lemma continuousSpinRepresentation_apply (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentation c hE μ n A f u =
      (helicityPhase c hE A : ℂ) ^ n *
        Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * (A.1.1 1 0 * helicityPhase c hE A)).re : ℝ) *
          Complex.I) * f ((helicityPhase c hE A)⁻¹ ^ 2 * u) := by
  rw [continuousSpinRepresentation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    masslessLittleGroupEquiv_symm_apply]
  simp [Circle.coe_exp]

/-- Take an element `x` of the semidirect product. Its little-group element is the null rotation
by `x.left` after the axial rotation of phase `x.right`. In the continuous-spin representation, the
new state at the direction `u` is `x.right ^ n * exp(i μ Re(u⁻¹ x.left))` times the old state at
`x.right⁻¹ ^ 2 * u`. -/
lemma continuousSpinRepresentation_masslessLittleGroupEquiv (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (x : Multiplicative ℂ ⋊[axialRotationAction] Circle) (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentation c hE μ n (masslessLittleGroupEquiv c hE x) f u =
      (x.right : ℂ) ^ n *
        Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * x.left.toAdd).re : ℝ) * Complex.I) *
          f (x.right⁻¹ ^ 2 * u) := by
  rw [continuousSpinRepresentation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  simp [Circle.coe_exp]

/-!

## B. The null rotations and the axial rotations

-/

/-- The null rotation by `z`, a translation of the transverse plane, multiplies the state at the
direction `u` by the plane-wave phase `exp(i μ Re(u⁻¹ z))`. Here `Re(u⁻¹ z)` is the scalar
product of `u` and `z` as vectors of the plane. -/
lemma continuousSpinRepresentation_nullRotation (hE : E ≠ 0) (μ : ℝ) (n : ℤ) (z : ℂ)
    (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentation c hE μ n (nullRotation c hE z) f u =
      Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) * Complex.I) * f u := by
  simpa using continuousSpinRepresentation_masslessLittleGroupEquiv hE μ n
    (SemidirectProduct.inl (.ofAdd z)) f u

/-- The axial rotation of phase `w` rotates the circle of directions by `w ^ 2`. The new state at
the direction `u` is `w ^ n` times the old state at `w⁻¹ ^ 2 * u`. -/
lemma continuousSpinRepresentation_axialRotation (hE : E ≠ 0) (μ : ℝ) (n : ℤ) (w : Circle)
    (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentation c hE μ n (axialRotation c hE w) f u =
      (w : ℂ) ^ n * f (w⁻¹ ^ 2 * u) := by
  simpa using continuousSpinRepresentation_masslessLittleGroupEquiv hE μ n
    (SemidirectProduct.inr w) f u

/-- The lifted rotation by the angle `θ` about the direction of motion is the axial rotation of the
phase `exp(i θ / 2)`. It rotates the circle of directions by `θ`. The new state at the direction
`u` is `exp(i n θ / 2)` times the old state at `exp(-i θ) * u`. -/
lemma continuousSpinRepresentation_axialRotation_circleExp (hE : E ≠ 0) (μ : ℝ) (n : ℤ) (θ : ℝ)
    (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentation c hE μ n (axialRotation c hE (Circle.exp (θ / 2))) f u =
      Complex.exp ((n / 2 * θ : ℝ) * Complex.I) * f (Circle.exp (-θ) * u) := by
  rw [continuousSpinRepresentation_axialRotation, ← Circle.coe_zpow, ← Circle.exp_intCast_mul,
    Circle.coe_exp, ← Circle.exp_neg, ← Circle.exp_natCast_mul]
  congr 4
  · ring
  · push_cast
    ring

/-- The lifted rotation by `2 π` about the direction of motion is the matrix `-1`
(`Lorentz.Vector.axialRotation_neg_one`). It acts in the continuous-spin representation by
`(-1) ^ n`. For even `n` the representation is single-valued. It is then a representation of the
little group of the Lorentz group. For odd `n` it is double-valued and needs the cover
`SL(2, ℂ)`. -/
lemma continuousSpinRepresentation_axialRotation_neg_one (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentation c hE μ n (axialRotation c hE (-1)) f u = (-1) ^ n * f u := by
  rw [continuousSpinRepresentation_axialRotation, inv_neg_one, neg_one_sq, one_mul,
    Circle.coe_neg, Circle.coe_one]

/-!

## C. Continuous spin and helicity

-/

/-- At zero radius every null rotation acts trivially, as in the helicity representations. -/
lemma continuousSpinRepresentation_zero_nullRotation (hE : E ≠ 0) (n : ℤ) (z : ℂ) :
    continuousSpinRepresentation c hE 0 n (nullRotation c hE z) = 1 := by
  ext f u
  simp [continuousSpinRepresentation_nullRotation]

/-- For a nonzero radius `μ`, the null rotation by `z` acts trivially only for `z = 0`. So no
nonzero translation of the transverse plane leaves every state unchanged. This separates the
continuous-spin representations from the helicity representations, where every null rotation
acts trivially. -/
lemma continuousSpinRepresentation_nullRotation_eq_one_iff (hE : E ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (n : ℤ) (z : ℂ) :
    continuousSpinRepresentation c hE μ n (nullRotation c hE z) = 1 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, nullRotation_zero, map_one]⟩
  by_contra hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set a := min 1 (Real.pi / (|μ| * ‖z‖))
  have ha : 0 < a := lt_min one_pos (div_pos Real.pi_pos (mul_pos (abs_pos.mpr hμ) hr))
  have hx : |μ * (‖z‖ * a)| ≤ Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ha, ← mul_assoc,
      ← le_div_iff₀' (mul_pos (abs_pos.mpr hμ) hr)]
    exact min_le_right _ _
  set u := Circle.exp (Complex.arg z + Real.arccos a)
  have hu : (((u⁻¹ : Circle) : ℂ) * z).re = ‖z‖ * a := by
    rw [← Circle.exp_neg, Circle.coe_exp]
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, Complex.re_ofReal_mul]
    rw [show (↑(-(Complex.arg z + Real.arccos a)) + ↑(Complex.arg z) : ℂ) =
      ↑(-Real.arccos a) by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_arccos (by linarith) (min_le_left _ _)]
  have h1 := congrFun (LinearMap.congr_fun h (fun _ => 1)) u
  rw [continuousSpinRepresentation_nullRotation, hu, one_apply_eq_self, mul_one] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le (μ * (‖z‖ * a)), Real.pi_pos])
    (by linarith [le_abs_self (μ * (‖z‖ * a)), Real.pi_pos])] at h2
  exact mul_ne_zero hμ (mul_ne_zero hr.ne' ha.ne') h2

/-- At zero radius, the state `u ↦ u ^ k` on the circle of directions transforms in the helicity
representation for `n - 2 k`, of helicity `k - n / 2`. So the zero-radius limit of a
continuous-spin representation contains every helicity that differs from `-n / 2` by an
integer. -/
lemma continuousSpinRepresentation_zero_apply_zpow (hE : E ≠ 0) (n k : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    continuousSpinRepresentation c hE 0 n A (fun u : Circle => (u : ℂ) ^ k) =
      fun u : Circle => helicityRepresentation c hE (n - 2 * k) A ((u : ℂ) ^ k) := by
  ext u
  have hw := Circle.coe_ne_zero (helicityPhase c hE A)
  rw [continuousSpinRepresentation_apply, helicityRepresentation_apply, zero_mul,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Circle.coe_mul, Circle.coe_pow,
    Circle.coe_inv, mul_zpow, zpow_sub₀ hw, ← zpow_natCast, ← zpow_mul, inv_zpow', div_eq_mul_inv,
    ← zpow_neg]
  ring_nf


/-!

## D. Unitarity and the two continuous-spin representations

-/

/-- The continuous-spin representations keep the modulus of a state, up to the rotation of the
circle of directions by the square of the helicity phase. Since this rotation keeps the length of
arcs, this is the pointwise form of unitarity on the square-integrable functions on the circle. -/
lemma norm_continuousSpinRepresentation_apply (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Circle → ℂ) (u : Circle) :
    ‖continuousSpinRepresentation c hE μ n A f u‖ = ‖f ((helicityPhase c hE A)⁻¹ ^ 2 * u)‖ := by
  rw [continuousSpinRepresentation_apply, norm_mul, norm_mul, norm_zpow, Circle.norm_coe,
    one_zpow, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Multiplication by the `k`th power of the direction on the circle intertwines the
continuous-spin representations whose integer labels differ by `2 * k`. -/
lemma continuousSpinRepresentation_add_two_mul_apply_mul (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Circle → ℂ) :
    continuousSpinRepresentation c hE μ (n + 2 * k) A (fun u : Circle => (u : ℂ) ^ k * f u) =
      fun u : Circle => (u : ℂ) ^ k * continuousSpinRepresentation c hE μ n A f u := by
  ext u
  have hw := Circle.coe_ne_zero (helicityPhase c hE A)
  rw [continuousSpinRepresentation_apply, continuousSpinRepresentation_apply, zpow_add₀ hw,
    Circle.coe_mul, Circle.coe_pow, Circle.coe_inv (helicityPhase c hE A), mul_zpow,
    inv_pow (helicityPhase c hE A : ℂ), inv_zpow, zpow_mul, zpow_ofNat]
  field_simp

/-- Multiplying every state by its direction `u` turns the continuous-spin representation for `n`
into the one for `n + 2`. This map is invertible, so the two representations are equivalent. Only
the parity of `n` matters: there are two continuous-spin representations for each radius, the
single-valued and the double-valued one. -/
lemma continuousSpinRepresentation_add_two_apply_mul (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Circle → ℂ) :
    continuousSpinRepresentation c hE μ (n + 2) A (fun u : Circle => (u : ℂ) * f u) =
      fun u : Circle => (u : ℂ) * continuousSpinRepresentation c hE μ n A f u := by
  simpa using continuousSpinRepresentation_add_two_mul_apply_mul hE μ n 1 A f

/-- The equivalence that raises the continuous-spin label `n` by an even integer `2 * k`.
It changes the phase at each direction on the circle without changing the radius `μ`. -/
noncomputable def continuousSpinRepresentationEquiv (c : SpeedOfLight) (hE : E ≠ 0)
    (μ : ℝ) (n k : ℤ) :
    (continuousSpinRepresentation c hE μ n).Equiv
      (continuousSpinRepresentation c hE μ (n + 2 * k)) :=
  Representation.Equiv.mk
    { toFun f u := (u : ℂ) ^ k * f u
      invFun f u := ((u : ℂ) ^ k)⁻¹ * f u
      map_add' f g := by ext; simp [mul_add]
      map_smul' a f := by ext; simp [mul_left_comm]
      left_inv f := by
        ext u
        exact inv_mul_cancel_left₀ (zpow_ne_zero _ (Circle.coe_ne_zero u)) _
      right_inv f := by
        ext u
        exact mul_inv_cancel_left₀ (zpow_ne_zero _ (Circle.coe_ne_zero u)) _ }
    (fun A => LinearMap.ext fun f =>
      (continuousSpinRepresentation_add_two_mul_apply_mul hE μ n k A f).symm)

/-- The phase for a shift of the continuous-spin label by `2 * k` is the direction `u`
raised to the integer power `k`. -/
lemma continuousSpinRepresentationEquiv_apply (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    (f : Circle → ℂ) (u : Circle) :
    continuousSpinRepresentationEquiv c hE μ n k f u = (u : ℂ) ^ k * f u := rfl

/-- Shifting the continuous-spin label by an even integer preserves the modulus of the
state at each direction on the circle. -/
lemma norm_continuousSpinRepresentationEquiv_apply (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    (f : Circle → ℂ) (u : Circle) :
    ‖continuousSpinRepresentationEquiv c hE μ n k f u‖ = ‖f u‖ := by
  rw [continuousSpinRepresentationEquiv_apply, norm_mul, norm_zpow, Circle.norm_coe,
    one_zpow, one_mul]

/-- Equivalent continuous-spin representations with labels `n` and `m` have the same sign
under the lifted rotation by `2 π` about the direction of motion. -/
lemma neg_one_zpow_eq_of_continuousSpinRepresentation_equiv {hE : E ≠ 0} {μ : ℝ} {n m : ℤ}
    (e : (continuousSpinRepresentation c hE μ n).Equiv
      (continuousSpinRepresentation c hE μ m)) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ m := by
  obtain ⟨f, hf⟩ := e.toLinearEquiv.surjective (fun _ => 1)
  have h := DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' (axialRotation c hE (-1))) f
  have hn : continuousSpinRepresentation c hE μ n (axialRotation c hE (-1)) f =
      (-1 : ℂ) ^ n • f := funext (continuousSpinRepresentation_axialRotation_neg_one hE μ n f)
  simp only [LinearMap.comp_apply, hn, map_smul] at h
  have h' := congrFun h 1
  rw [Pi.smul_apply, smul_eq_mul, continuousSpinRepresentation_axialRotation_neg_one] at h'
  have hf' : e f 1 = 1 := congrFun hf 1
  simpa [hf'] using h'

/-- At fixed radius the continuous-spin representations are equivalent exactly when their
integer labels have the same parity. For label `n`, the lifted rotation by `2 π` acts by
`(-1) ^ n`, distinguishing the two classes. For a nonzero radius these are the single-valued and
the double-valued representation of Wigner, 1939, section 7, part B. -/
lemma nonempty_continuousSpinRepresentation_equiv_iff (hE : E ≠ 0) (μ : ℝ) (n m : ℤ) :
    Nonempty ((continuousSpinRepresentation c hE μ n).Equiv
      (continuousSpinRepresentation c hE μ m)) ↔ Even (m - n) := by
  constructor
  · rintro ⟨e⟩
    have parity : (-1 : ℂ) ^ n = (-1 : ℂ) ^ m ↔ Even (m - n) := by
      rw [eq_comm, ← div_eq_one_iff_eq (zpow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)),
        ← zpow_sub₀ (by norm_num), neg_one_zpow_eq_ite]
      split <;> norm_num [*]
    exact parity.mp (neg_one_zpow_eq_of_continuousSpinRepresentation_equiv e)
  · rintro ⟨k, hk⟩
    rw [show m = n + 2 * k by omega]
    exact ⟨continuousSpinRepresentationEquiv c hE μ n k⟩

/-!

## E. Square-integrable states

-/

section SquareIntegrable

open MeasureTheory

variable {ν : Measure Circle}

/-- Take a measure `ν` on the circle of directions that is unchanged by rotations of the circle.
Two states that agree at almost every direction still agree at almost every direction after a
little-group transformation. The transformation rotates the circle, and the rotation carries sets
of measure zero to sets of measure zero. So the continuous-spin representation acts on states up
to such sets, as needed for the Hilbert space of square-integrable states. -/
lemma continuousSpinRepresentation_ae_eq [ν.IsMulLeftInvariant] (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) {f f' : Circle → ℂ} (h : f =ᵐ[ν] f') :
    continuousSpinRepresentation c hE μ n A f =ᵐ[ν]
      continuousSpinRepresentation c hE μ n A f' := by
  have hw := (measurePreserving_mul_left ν
    ((helicityPhase c hE A)⁻¹ ^ 2)).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hw] with u hu
  rw [Function.comp_apply, Function.comp_apply] at hu
  rw [continuousSpinRepresentation_apply, continuousSpinRepresentation_apply, hu]

/-- Take a measure `ν` on the circle of directions that is unchanged by rotations of the circle.
Every little-group transformation sends a measurable state to a measurable one. Here measurable
means almost everywhere strongly measurable for `ν`. The phase is continuous in the direction, and
the old state is read off at the rotated direction. -/
lemma aestronglyMeasurable_continuousSpinRepresentation [ν.IsMulLeftInvariant] (hE : E ≠ 0)
    (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) {f : Circle → ℂ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (continuousSpinRepresentation c hE μ n A f) ν := by
  have he : continuousSpinRepresentation c hE μ n A f = (fun u : Circle =>
      (helicityPhase c hE A : ℂ) ^ n *
        Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * (A.1.1 1 0 * helicityPhase c hE A)).re : ℝ) *
          Complex.I)) * (f ∘ fun u => (helicityPhase c hE A)⁻¹ ^ 2 * u) :=
    funext fun u => continuousSpinRepresentation_apply hE μ n A f u
  rw [he]
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
    (hf.comp_measurePreserving (measurePreserving_mul_left ν _))

/-- Take a measure `ν` on the circle of directions that is unchanged by rotations of the circle.
Every little-group transformation keeps the `Lᵖ` norm of a measurable state, for every exponent
`p`. For `p = 2` this is the norm of the Hilbert space of states, so the continuous-spin
representation is unitary. The modulus of the new state at each direction is that of the old one
at the rotated direction, and the measure is unchanged by the rotation. -/
lemma eLpNorm_continuousSpinRepresentation [ν.IsMulLeftInvariant] (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) {f : Circle → ℂ} (hf : AEStronglyMeasurable f ν) (p : ENNReal) :
    eLpNorm (continuousSpinRepresentation c hE μ n A f) p ν = eLpNorm f p ν := by
  have hw := measurePreserving_mul_left ν ((helicityPhase c hE A)⁻¹ ^ 2)
  rw [← eLpNorm_comp_measurePreserving hf hw]
  exact eLpNorm_congr_norm_ae (aestronglyMeasurable_continuousSpinRepresentation hE μ n A hf)
    (hf.comp_measurePreserving hw)
    (ae_of_all _ (norm_continuousSpinRepresentation_apply hE μ n A f))

/-- Take a measure `ν` on the circle of directions that is unchanged by rotations of the circle.
Every little-group transformation sends a state in `Lᵖ(ν)` to one in `Lᵖ(ν)`, for every exponent
`p`. For `p = 2` the square-integrable states are carried to square-integrable states. -/
lemma memLp_continuousSpinRepresentation [ν.IsMulLeftInvariant] (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) {f : Circle → ℂ} {p : ENNReal} (hf : MemLp f p ν) :
    MemLp (continuousSpinRepresentation c hE μ n A f) p ν :=
  (hf.comp_measurePreserving
    (measurePreserving_mul_left ν ((helicityPhase c hE A)⁻¹ ^ 2))).congr_norm
    (aestronglyMeasurable_continuousSpinRepresentation hE μ n A hf.aestronglyMeasurable)
    (ae_of_all _ fun u => (norm_continuousSpinRepresentation_apply hE μ n A f u).symm)

/-- Shifting the continuous-spin label by `2 * k` multiplies each state by a phase at each
direction. So two states that agree at almost every direction still do after the shift. -/
lemma continuousSpinRepresentationEquiv_ae_eq (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    {f f' : Circle → ℂ} (h : f =ᵐ[ν] f') :
    continuousSpinRepresentationEquiv c hE μ n k f =ᵐ[ν]
      continuousSpinRepresentationEquiv c hE μ n k f' := by
  filter_upwards [h] with u hu
  rw [continuousSpinRepresentationEquiv_apply, continuousSpinRepresentationEquiv_apply, hu]

/-- Shifting the continuous-spin label by `2 * k` sends a measurable state to a measurable one,
since the phase `u ^ k` is continuous in the direction `u`. -/
lemma aestronglyMeasurable_continuousSpinRepresentationEquiv (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    {f : Circle → ℂ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (continuousSpinRepresentationEquiv c hE μ n k f) ν :=
  (continuous_subtypeVal.zpow₀ k fun u => Or.inl (Circle.coe_ne_zero u)).aestronglyMeasurable.mul
    hf

/-- Shifting the continuous-spin label by `2 * k` keeps the `Lᵖ` norm of a measurable state, for
any measure `ν` on the circle and every exponent `p`. -/
lemma eLpNorm_continuousSpinRepresentationEquiv (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    {f : Circle → ℂ} (hf : AEStronglyMeasurable f ν) (p : ENNReal) :
    eLpNorm (continuousSpinRepresentationEquiv c hE μ n k f) p ν = eLpNorm f p ν :=
  eLpNorm_congr_norm_ae (aestronglyMeasurable_continuousSpinRepresentationEquiv hE μ n k hf) hf
    (ae_of_all _ (norm_continuousSpinRepresentationEquiv_apply hE μ n k f))

/-- Shifting the continuous-spin label by `2 * k` sends a state in `Lᵖ(ν)` to one in `Lᵖ(ν)`, for
any measure `ν` on the circle and every exponent `p`. -/
lemma memLp_continuousSpinRepresentationEquiv (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    {f : Circle → ℂ} {p : ENNReal} (hf : MemLp f p ν) :
    MemLp (continuousSpinRepresentationEquiv c hE μ n k f) p ν :=
  hf.congr_norm
    (aestronglyMeasurable_continuousSpinRepresentationEquiv hE μ n k hf.aestronglyMeasurable)
    (ae_of_all _ fun u => (norm_continuousSpinRepresentationEquiv_apply hE μ n k f u).symm)

end SquareIntegrable

end Vector

end Lorentz
