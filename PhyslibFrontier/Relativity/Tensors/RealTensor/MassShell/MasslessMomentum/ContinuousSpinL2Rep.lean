/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.LpSpace.Indicator
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.ContinuousSpinRep
/-!

# The continuous-spin representations on square-integrable states

## i. Overview

In a continuous-spin representation of the lifted massless little group
(`Lorentz.Vector.continuousSpinRepresentation`), a state is a function `f : Circle → ℂ` of the
direction `u` on a circle of radius `μ` in the plane transverse to the motion. Quantum mechanics
needs a Hilbert space of states. Take a measure `ν` on the circle of directions that is unchanged
by rotations of the circle. An example is the length of arcs, or Mathlib's Haar measure
`MeasureTheory.Measure.haar` on `Circle`, which is finite and nonzero. Two states that agree at
almost every direction describe the same state. So the Hilbert space is `Lp ℂ 2 ν`, the
square-integrable states.

A null rotation multiplies a state by a phase at each direction. An axial rotation rotates the
circle, which keeps the measure, and multiplies by a phase. So each little-group transformation
keeps the norm of a state, and the continuous-spin representation acts on this Hilbert space as a
unitary representation (`Lorentz.Vector.continuousSpinL2Representation`). It keeps the inner
product of any two states.

At zero radius every null rotation acts trivially. At nonzero radius distinct null rotations
send the constant state of value one to distinct states for any finite nonzero invariant measure.
Indeed, the phase is continuous and every nonempty open arc has positive measure.

Multiplying every state by `u ^ k` is a unitary map of the Hilbert space onto itself. It
intertwines the representations for the integer labels `n` and `n + 2 k`. The lifted rotation by
`2 π` about the direction of motion acts by `(-1) ^ n` on the whole Hilbert space. So, for a
nonzero finite measure, there are exactly two continuous-spin representations for each radius on
square-integrable states too: the single-valued one for even `n`, and the double-valued one for
odd `n`.

For a finite measure, the transformed state depends continuously on the little-group element and
on the old state together. A small change of the little-group element changes the phase only a
little at every direction, and turns the circle only a little. Turning a square-integrable state
is continuous in the angle by Mathlib's `MeasureTheory.Lp.instContinuousSMulDomMulAct`. This
continuity is what Wigner's induction needs to build the one-particle states of a
continuous-spin particle (`Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpin`).

## ii. Key results

- `Lorentz.Vector.continuousSpinL2Representation` : the continuous-spin representation on the
  square-integrable states on the circle.
- `Lorentz.Vector.coeFn_continuousSpinL2Representation` : at almost every direction, it acts by
  `Lorentz.Vector.continuousSpinRepresentation`.
- `Lorentz.Vector.inner_continuousSpinL2Representation_nullRotation` : the overlap of a state with
  a null-rotated state is the integral of the plane-wave phase times their pointwise overlap.
- `Lorentz.Vector.continuousSpinL2Representation_axialRotation_neg_one` : the lifted rotation by
  `2 π` acts by `(-1) ^ n`.
- `Lorentz.Vector.continuousSpinL2Representation_nullRotation_eq_one_iff` : at nonzero radius
  only the identity null rotation acts trivially for a finite nonzero invariant measure.
- `Lorentz.Vector.inner_continuousSpinL2Representation` : the representation is unitary.
- `Lorentz.Vector.continuousSpinL2RepresentationEquiv` : the equivalence for an even shift of the
  integer label.
- `Lorentz.Vector.nonempty_continuousSpinL2Representation_equiv_iff` : for a nonzero finite
  measure, two representations of the same radius are equivalent exactly when their labels have the
  same parity.
- `Lorentz.Vector.continuous_continuousSpinL2Representation_apply` : for a finite measure, the
  transformed state depends continuously on the little-group element and the state together.

## iii. Table of contents

- A. The representation on square-integrable states
- B. The null rotations and the axial rotations
- C. Unitarity
- D. The two continuous-spin representations
- E. Continuity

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

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup MeasureTheory

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The representation on square-integrable states

-/

/-- The continuous-spin representation of the lifted little group of a massless particle on the
Hilbert space of square-integrable states. The particle has nonzero energy `E` and moves along the
z axis, and `c` is the speed of light. The radius of the circle is `μ` and the integer label is
`n`. The states are square integrable for a measure `ν` on the circle of directions that is
unchanged by rotations. A state is a function on the circle, up to changes on a set of directions
of measure zero. A little-group element acts by `Lorentz.Vector.continuousSpinRepresentation` on
any function representing the state. The result is square integrable and does not depend on which
representing function is chosen. -/
def continuousSpinL2Representation (c : SpeedOfLight) (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (ν : Measure Circle) [ν.IsMulLeftInvariant] :
    Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) (Lp ℂ 2 ν) where
  toFun A :=
    { toFun f := (memLp_continuousSpinRepresentation hE μ n A (Lp.memLp f)).toLp
          (continuousSpinRepresentation c hE μ n A f)
      map_add' f f' := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [continuousSpinRepresentation_ae_eq hE μ n A (Lp.coeFn_add f f')]
          with u hu
        rw [hu, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [continuousSpinRepresentation_ae_eq hE μ n A (Lp.coeFn_smul a f)]
          with u hu
        rw [hu, map_smul] }
  map_one' := LinearMap.ext fun f =>
    (MemLp.toLp_congr (memLp_continuousSpinRepresentation hE μ n 1 (Lp.memLp f)) (Lp.memLp f)
      (ae_of_all _ fun u =>
      congrFun (LinearMap.congr_fun (map_one (continuousSpinRepresentation c hE μ n)) f) u)).trans
      (Lp.toLp_coeFn f _)
  map_mul' A B := LinearMap.ext fun f => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [continuousSpinRepresentation_ae_eq hE μ n A
      (MemLp.coeFn_toLp (memLp_continuousSpinRepresentation hE μ n B (Lp.memLp f)))] with u hu
    rw [hu, map_mul]
    rfl

variable {ν : Measure Circle} [ν.IsMulLeftInvariant]

/-- The transformed state is the class of the transformed function on the circle. -/
lemma continuousSpinL2Representation_apply (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Lp ℂ 2 ν) :
    continuousSpinL2Representation c hE μ n ν A f =
      (memLp_continuousSpinRepresentation hE μ n A (Lp.memLp f)).toLp
        (continuousSpinRepresentation c hE μ n A f) := rfl

/-- At almost every direction on the circle, the transformed state is given by
`Lorentz.Vector.continuousSpinRepresentation` applied to the old state. -/
lemma coeFn_continuousSpinL2Representation (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Lp ℂ 2 ν) :
    continuousSpinL2Representation c hE μ n ν A f =ᵐ[ν]
      continuousSpinRepresentation c hE μ n A f :=
  MemLp.coeFn_toLp (memLp_continuousSpinRepresentation hE μ n A (Lp.memLp f))

/-!

## B. The null rotations and the axial rotations

-/

/-- The null rotation by `z` multiplies the state at almost every direction `u` by the plane-wave
phase `exp(i μ Re(u⁻¹ z))`, with `μ` the radius of the circle. -/
lemma coeFn_continuousSpinL2Representation_nullRotation (hE : E ≠ 0) (μ : ℝ) (n : ℤ) (z : ℂ)
    (f : Lp ℂ 2 ν) :
    continuousSpinL2Representation c hE μ n ν (nullRotation c hE z) f =ᵐ[ν]
      fun u => Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) * Complex.I) * f u := by
  filter_upwards [coeFn_continuousSpinL2Representation hE μ n (nullRotation c hE z) f] with u hu
  rw [hu, continuousSpinRepresentation_nullRotation]

/-- The overlap of a state with a null-rotated state is the integral, over the circle of
directions, of the plane-wave phase of the null rotation times the pointwise overlap of the two
states. -/
lemma inner_continuousSpinL2Representation_nullRotation (hE : E ≠ 0) (μ : ℝ) (n : ℤ) (z : ℂ)
    (f g : Lp ℂ 2 ν) :
    inner ℂ g (continuousSpinL2Representation c hE μ n ν (nullRotation c hE z) f) =
      ∫ u, Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) * Complex.I) *
        inner ℂ (g u) (f u) ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuousSpinL2Representation_nullRotation (c := c) hE μ n z f]
    with u hu
  rw [hu]
  simp only [RCLike.inner_apply]
  ring

/-- The axial rotation of phase `w` rotates the circle of directions by `w ^ 2`. At almost every
direction `u`, the new state is `w ^ n` times the old state at `w⁻¹ ^ 2 * u`, with `n` the integer
label of the representation. -/
lemma coeFn_continuousSpinL2Representation_axialRotation (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (w : Circle) (f : Lp ℂ 2 ν) :
    continuousSpinL2Representation c hE μ n ν (axialRotation c hE w) f =ᵐ[ν]
      fun u => (w : ℂ) ^ n * f (w⁻¹ ^ 2 * u) := by
  filter_upwards [coeFn_continuousSpinL2Representation hE μ n (axialRotation c hE w) f] with u hu
  rw [hu, continuousSpinRepresentation_axialRotation]

/-- The lifted rotation by `2 π` about the direction of motion is the axial rotation of phase
`-1`. It multiplies every square-integrable state by `(-1) ^ n`, where `n` is the integer label of
the representation. So the representation is single-valued for even `n` and double-valued for
odd `n`. -/
lemma continuousSpinL2Representation_axialRotation_neg_one (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (f : Lp ℂ 2 ν) :
    continuousSpinL2Representation c hE μ n ν (axialRotation c hE (-1)) f = (-1 : ℂ) ^ n • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousSpinL2Representation hE μ n (axialRotation c hE (-1)) f,
    Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with u hu hu'
  rw [hu, hu', Pi.smul_apply, smul_eq_mul, continuousSpinRepresentation_axialRotation_neg_one]

/-- At zero radius every null rotation acts trivially on the square-integrable states, as in the
helicity representations. -/
lemma continuousSpinL2Representation_zero_nullRotation (hE : E ≠ 0) (n : ℤ) (z : ℂ) :
    continuousSpinL2Representation c hE 0 n ν (nullRotation c hE z) = 1 := by
  refine LinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_continuousSpinL2Representation hE 0 n (nullRotation c hE z) f] with u hu
  rw [hu, continuousSpinRepresentation_zero_nullRotation, one_apply_eq_self, one_apply_eq_self]

section

variable [IsFiniteMeasure ν] [NeZero ν] {μ : ℝ}

/-- For a finite nonzero rotation-invariant measure `ν` on the circle and nonzero radius `μ`,
only the identity null rotation fixes the constant state of value one. -/
lemma continuousSpinL2Representation_nullRotation_const_one_eq_self_iff (hE : E ≠ 0)
    (hμ : μ ≠ 0) (n : ℤ) (z : ℂ) :
    continuousSpinL2Representation c hE μ n ν (nullRotation c hE z) (Lp.const 2 ν 1) =
      Lp.const 2 ν 1 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, nullRotation_zero, map_one, one_apply_eq_self]⟩
  have he : (fun u : Circle => Complex.exp ((μ * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) *
      Complex.I)) =ᵐ[ν] fun _ => (1 : ℂ) := by
    have ha :=
      coeFn_continuousSpinL2Representation_nullRotation (c := c) hE μ n z (Lp.const 2 ν 1)
    rw [h] at ha
    filter_upwards [ha, Lp.coeFn_const 2 ν (1 : ℂ)] with u hu hu'
    simpa only [hu', Function.const_apply, mul_one] using hu.symm
  have hp := Measure.eq_of_ae_eq he (by fun_prop) continuous_const
  apply (continuousSpinRepresentation_nullRotation_eq_one_iff (c := c) hE hμ n z).mp
  refine LinearMap.ext fun f => funext fun u => ?_
  rw [continuousSpinRepresentation_nullRotation, congrFun hp u, one_mul, one_apply_eq_self]

/-- For a finite nonzero rotation-invariant measure `ν` on the circle and nonzero radius `μ`,
only the identity null rotation acts trivially on all square-integrable states. -/
lemma continuousSpinL2Representation_nullRotation_eq_one_iff (hE : E ≠ 0) (hμ : μ ≠ 0)
    (n : ℤ) (z : ℂ) :
    continuousSpinL2Representation c hE μ n ν (nullRotation c hE z) = 1 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, nullRotation_zero, map_one]⟩
  rw [← continuousSpinL2Representation_nullRotation_const_one_eq_self_iff
    (c := c) (ν := ν) hE hμ n z, h, one_apply_eq_self]

/-- For a finite nonzero rotation-invariant measure `ν` on the circle and nonzero radius `μ`,
distinct null rotations send the constant state of value one to distinct states. -/
lemma continuousSpinL2Representation_nullRotation_const_one_injective (hE : E ≠ 0)
    (hμ : μ ≠ 0) (n : ℤ) :
    Function.Injective fun z => continuousSpinL2Representation c hE μ n ν
      (nullRotation c hE z) (Lp.const 2 ν 1) := by
  intro z w h
  beta_reduce at h
  apply sub_eq_zero.mp
  rw [← continuousSpinL2Representation_nullRotation_const_one_eq_self_iff
    (c := c) (ν := ν) hE hμ n, sub_eq_neg_add, nullRotation_add, nullRotation_neg,
    map_mul, mul_apply_eq_comp, h, Representation.inv_self_apply]

end

/-!

## C. Unitarity

-/

/-- Every little-group transformation keeps the norm of each square-integrable state. -/
lemma norm_continuousSpinL2Representation (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f : Lp ℂ 2 ν) :
    ‖continuousSpinL2Representation c hE μ n ν A f‖ = ‖f‖ := by
  rw [continuousSpinL2Representation_apply, Lp.norm_toLp,
    eLpNorm_continuousSpinRepresentation hE μ n A (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- Every little-group transformation keeps the inner product of any two square-integrable
states. So the continuous-spin representation is unitary, as quantum mechanics requires of a
symmetry. -/
lemma inner_continuousSpinL2Representation (hE : E ≠ 0) (μ : ℝ) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (f f' : Lp ℂ 2 ν) :
    inner ℂ (continuousSpinL2Representation c hE μ n ν A f)
        (continuousSpinL2Representation c hE μ n ν A f') = inner ℂ f f' :=
  (⟨continuousSpinL2Representation c hE μ n ν A,
    norm_continuousSpinL2Representation hE μ n A⟩ :
      Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν).inner_map_map f f'

/-!

## D. The two continuous-spin representations

-/

variable (c ν) in
/-- The equivalence of the square-integrable continuous-spin representations with integer labels
`n` and `n + 2 * k`, at the same radius `μ`. It multiplies the state at each direction `u` by
`u ^ k`, as `Lorentz.Vector.continuousSpinRepresentationEquiv` does. Its inverse multiplies by
`u ^ (-k)`. -/
def continuousSpinL2RepresentationEquiv (hE : E ≠ 0) (μ : ℝ) (n k : ℤ) :
    (continuousSpinL2Representation c hE μ n ν).Equiv
      (continuousSpinL2Representation c hE μ (n + 2 * k) ν) :=
  Representation.Equiv.mk
    { toFun f := (memLp_continuousSpinRepresentationEquiv hE μ n k (Lp.memLp f)).toLp
          (continuousSpinRepresentationEquiv c hE μ n k f)
      invFun f := (memLp_continuousSpinRepresentationEquiv hE μ (n + 2 * k) (-k)
          (Lp.memLp f)).toLp (continuousSpinRepresentationEquiv c hE μ (n + 2 * k) (-k) f)
      map_add' f f' := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [continuousSpinRepresentationEquiv_ae_eq hE μ n k (Lp.coeFn_add f f')]
          with u hu
        rw [hu, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [continuousSpinRepresentationEquiv_ae_eq hE μ n k (Lp.coeFn_smul a f)]
          with u hu
        rw [hu, map_smul]
      left_inv f := by
        refine (MemLp.toLp_congr _ (Lp.memLp f) ?_).trans (Lp.toLp_coeFn f _)
        filter_upwards [continuousSpinRepresentationEquiv_ae_eq hE μ (n + 2 * k) (-k)
          (MemLp.coeFn_toLp (memLp_continuousSpinRepresentationEquiv hE μ n k (Lp.memLp f)))]
          with u hu
        rw [hu, continuousSpinRepresentationEquiv_apply, continuousSpinRepresentationEquiv_apply,
          zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ (Circle.coe_ne_zero u))]
      right_inv f := by
        refine (MemLp.toLp_congr _ (Lp.memLp f) ?_).trans (Lp.toLp_coeFn f _)
        filter_upwards [continuousSpinRepresentationEquiv_ae_eq hE μ n k
          (MemLp.coeFn_toLp (memLp_continuousSpinRepresentationEquiv hE μ (n + 2 * k) (-k)
            (Lp.memLp f)))] with u hu
        rw [hu, continuousSpinRepresentationEquiv_apply, continuousSpinRepresentationEquiv_apply,
          zpow_neg, mul_inv_cancel_left₀ (zpow_ne_zero _ (Circle.coe_ne_zero u))] }
    (fun A => LinearMap.ext fun f => by
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        continuousSpinL2Representation_apply]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [continuousSpinRepresentationEquiv_ae_eq hE μ n k
          (MemLp.coeFn_toLp (memLp_continuousSpinRepresentation hE μ n A (Lp.memLp f))),
        continuousSpinRepresentation_ae_eq hE μ (n + 2 * k) A
          (MemLp.coeFn_toLp (memLp_continuousSpinRepresentationEquiv hE μ n k (Lp.memLp f)))]
        with u hu hu'
      rw [hu, hu']
      exact congrFun (continuousSpinRepresentation_add_two_mul_apply_mul hE μ n k A f).symm u)

/-- The equivalence for a shift of the label by `2 * k` sends a state to the class of the function
multiplied by `u ^ k` at each direction `u`. -/
lemma continuousSpinL2RepresentationEquiv_apply (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    (f : Lp ℂ 2 ν) :
    continuousSpinL2RepresentationEquiv c ν hE μ n k f =
      (memLp_continuousSpinRepresentationEquiv hE μ n k (Lp.memLp f)).toLp
        (continuousSpinRepresentationEquiv c hE μ n k f) := rfl

/-- The equivalence for a shift of the label by `2 * k` multiplies the state at almost every
direction `u` by `u ^ k`. -/
lemma coeFn_continuousSpinL2RepresentationEquiv (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    (f : Lp ℂ 2 ν) :
    continuousSpinL2RepresentationEquiv c ν hE μ n k f =ᵐ[ν] fun u => (u : ℂ) ^ k * f u :=
  MemLp.coeFn_toLp (memLp_continuousSpinRepresentationEquiv hE μ n k (Lp.memLp f))

/-- The equivalence shifting the continuous-spin label by twice the mode number sends the
constant state of value one to that Fourier mode. -/
lemma coeFn_continuousSpinL2RepresentationEquiv_const_one [IsFiniteMeasure ν]
    (hE : E ≠ 0) (μ : ℝ) (n k : ℤ) :
    continuousSpinL2RepresentationEquiv c ν hE μ n k (Lp.const 2 ν 1) =ᵐ[ν]
      fun u => (u : ℂ) ^ k := by
  filter_upwards [coeFn_continuousSpinL2RepresentationEquiv (c := c) hE μ n k
    (Lp.const 2 ν 1), Lp.coeFn_const 2 ν (1 : ℂ)] with u hu hu'
  simpa only [hu', Function.const_apply, mul_one] using hu

/-- The equivalence for a shift of the label by `2 * k` keeps the norm of every state. So the two
representations are unitarily equivalent. -/
lemma norm_continuousSpinL2RepresentationEquiv (hE : E ≠ 0) (μ : ℝ) (n k : ℤ)
    (f : Lp ℂ 2 ν) :
    ‖continuousSpinL2RepresentationEquiv c ν hE μ n k f‖ = ‖f‖ := by
  rw [continuousSpinL2RepresentationEquiv_apply, Lp.norm_toLp,
    eLpNorm_continuousSpinRepresentationEquiv hE μ n k (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- Equivalent square-integrable continuous-spin representations with labels `n` and `m` have the
same sign under the lifted rotation by `2 π` about the direction of motion. The measure `ν` must
be finite and nonzero, so that there are nonzero square-integrable states. -/
lemma neg_one_zpow_eq_of_continuousSpinL2Representation_equiv [IsFiniteMeasure ν] [NeZero ν]
    {hE : E ≠ 0} {μ : ℝ} {n m : ℤ}
    (e : (continuousSpinL2Representation c hE μ n ν).Equiv
      (continuousSpinL2Representation c hE μ m ν)) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ m :=
  e.eq_of_forall_apply_eq_smul (continuousSpinL2Representation_axialRotation_neg_one hE μ n)
    (continuousSpinL2Representation_axialRotation_neg_one hE μ m)

/-- For a nonzero finite rotation-invariant measure on the circle, such as the Haar measure, the
square-integrable continuous-spin representations of the same radius are equivalent exactly when
their integer labels have the same parity. So there are two of them for each radius. For
a nonzero radius these are the single-valued and the double-valued representation of Wigner, 1939,
section 7, part B. -/
lemma nonempty_continuousSpinL2Representation_equiv_iff [IsFiniteMeasure ν] [NeZero ν]
    (hE : E ≠ 0) (μ : ℝ) (n m : ℤ) :
    Nonempty ((continuousSpinL2Representation c hE μ n ν).Equiv
      (continuousSpinL2Representation c hE μ m ν)) ↔ Even (m - n) := by
  constructor
  · rintro ⟨e⟩
    have h := neg_one_zpow_eq_of_continuousSpinL2Representation_equiv e
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at h
    rw [Int.even_sub]
    split_ifs at h <;> norm_num at h <;> tauto
  · rintro ⟨k, hk⟩
    rw [show m = n + 2 * k by omega]
    exact ⟨continuousSpinL2RepresentationEquiv c ν hE μ n k⟩

/-!

## E. Continuity

-/

/-- For a finite rotation-invariant measure `ν` on the circle of directions, the transformed
square-integrable state depends continuously on the little-group element and the old state
together. -/
lemma continuous_continuousSpinL2Representation_apply [IsFiniteMeasure ν] (hE : E ≠ 0) (μ : ℝ)
    (n : ℤ) :
    Continuous fun x : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup × Lp ℂ 2 ν =>
      continuousSpinL2Representation c hE μ n ν x.1 x.2 := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let φ : C((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup, C(Circle, ℂ)) :=
    ContinuousMap.curry ⟨fun x => (helicityPhase c hE x.1 : ℂ) ^ n *
        Complex.exp ((μ * (((x.2⁻¹ : Circle) : ℂ) *
          (x.1.1.1 1 0 * helicityPhase c hE x.1)).re : ℝ) * Complex.I), by
      have := continuous_helicityPhase (c := c) hE
      refine Continuous.mul (Continuous.zpow₀ (by fun_prop) n
        (fun _ => .inl (Circle.coe_ne_zero _))) ?_
      fun_prop⟩
  have key : ∀ x : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup × Lp ℂ 2 ν,
      continuousSpinL2Representation c hE μ n ν x.1 x.2 =
        (ContinuousLinearMap.lsmul ℂ ℂ).holderL ν ⊤ 2 2
          (ContinuousMap.toLp ⊤ ν ℂ (φ x.1))
          (DomMulAct.mk ((helicityPhase c hE x.1)⁻¹ ^ 2) • x.2) := by
    intro x
    refine Lp.ext ?_
    filter_upwards [coeFn_continuousSpinL2Representation hE μ n x.1 x.2,
      ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.lsmul ℂ ℂ)
        (ContinuousMap.toLp ⊤ ν ℂ (φ x.1))
        (DomMulAct.mk ((helicityPhase c hE x.1)⁻¹ ^ 2) • x.2),
      ContinuousMap.coeFn_toLp (E := ℂ) (p := ⊤) (𝕜 := ℂ) ν (φ x.1),
      DomMulAct.smul_Lp_ae_eq (DomMulAct.mk ((helicityPhase c hE x.1)⁻¹ ^ 2)) x.2]
      with u h1 h2 h3 h4
    rw [h1, ContinuousLinearMap.holderL_apply_apply, h2, h3, h4,
      continuousSpinRepresentation_apply]
    simp [φ, smul_eq_mul]
  simp only [key]
  refine (((ContinuousLinearMap.lsmul ℂ ℂ).holderL ν ⊤ 2 2).continuous.comp
    ((ContinuousMap.toLp ⊤ ν ℂ).continuous.comp (φ.continuous.comp continuous_fst))).clm_apply ?_
  exact continuous_smul.comp₂ (DomMulAct.continuous_mk.comp
    (((continuous_helicityPhase hE).comp continuous_fst).inv.pow 2)) continuous_snd

end Vector

end Lorentz
