/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitMeasure
public import Mathlib.Analysis.Matrix.MeasurableSpace
/-!

# The light-front boost of a massless particle

## i. Overview

Wigner's one-particle states of a massless particle are built from the states of a reference
momentum. Here it is `masslessMomentum c E 2`, of energy `E > 0` along the z axis. `c` is the
speed of light. Each four-momentum `p` on the massless mass shell needs a Lorentz transformation
taking the reference momentum to `p`. We give an explicit choice in the double cover `SL(2, ℂ)`,
the light-front boost `Lorentz.ISL2C.lightFrontBoost`. It is the massless counterpart of the
standard boost `Lorentz.ISL2C.standardBoost` of a massive particle.

We write `p⁰` for `p (Sum.inl 0)` and `p_x`, `p_y`, `p_z` for `p (Sum.inr 0)`, `p (Sum.inr 1)`,
`p (Sum.inr 2)`. The light-front momentum `p⁰ + p_z` is positive on the massless mass shell,
except on the ray of particles moving along the negative z axis. Where it is positive, the
light-front boost is the upper triangular matrix `!![s⁻¹, w / s; 0, s]`. Here
`s = √(c (p⁰ + p_z) / (2 E))` and `w = (-p_x + p_y I) c / (2 E)`. Its second column is the
spinor of `p` (`Lorentz.Vector.toLorentzGroup_smul_masslessMomentum`). The diagonal part is a
boost along the z axis, and the off-diagonal entry adds a transverse momentum. These upper
triangular matrices with a positive real diagonal are the light-front boosts, and they form a
group. On the remaining ray we take `!![0, s; -s⁻¹, 0]`, with `s = √(c p⁰ / E)`: a boost along
the z axis followed by a rotation by `π` about the y axis. By a topological argument, no choice
is continuous on the whole mass shell. The light-front boost is continuous off the special ray.
It is a measurable function of the four-momentum, the regularity needed later for
square-integrable wave functions on the orbit. The special ray carries no measure
(`Lorentz.Vector.masslessOrbitMeasure_setOf_add_nonpos`). So along the orbit the light-front boost
is continuous at almost every four-momentum, which makes the one-particle representations built on
it strongly continuous.

The light-front boost at `p` is the only light-front boost taking the reference momentum to `p`.
So for a light-front boost `A`, `A` times the light-front boost at `p` is the light-front boost at
the new momentum, and the Wigner element of `A` is the identity. The light-front spin of a
massless particle is unchanged by light-front boosts, for example by boosts along the z axis.
More generally, let the Lorentz part be any upper triangular matrix. Its bottom-right entry is a
positive number times a phase `w`. Then the Wigner element is the axial rotation of `w`
(`Lorentz.Vector.axialRotation`), the same at every momentum with positive light-front momentum.
For example, a rotation about the z axis is its own Wigner element.

Physlib sends a four-momentum `p` to the Hermitian matrix `p⁰ - p⃗·σ⃗`. With the opposite sign,
used by Polyzou, Glöckle and Witała, the light-front boosts are lower triangular.

## ii. Key results

- `Lorentz.ISL2C.lightFrontBoost` : the light-front boost, as standard Lorentz transformations of
  the massless orbit.
- `Lorentz.ISL2C.coe_lightFrontBoost` : its matrix where the light-front momentum is positive.
- `Lorentz.ISL2C.continuousOn_coe_lightFrontBoost` : it is continuous where the light-front
  momentum is positive.
- `Lorentz.ISL2C.ae_continuousAt_coe_lightFrontBoost` : along the massless orbit it is
  continuous at almost every four-momentum.
- `Lorentz.ISL2C.measurable_coe_lightFrontBoost` : it is measurable.
- `Lorentz.ISL2C.lightFrontBoost_toLorentzGroup_smul_masslessMomentum` : the light-front boost
  at a four-momentum is the only light-front boost that takes the reference momentum to it.
- `Lorentz.ISL2C.lightFrontBoost_masslessMomentum_self` : at the reference momentum it is the
  identity.
- `Lorentz.ISL2C.wignerElement_lightFrontBoost_eq_axialRotation` : the Wigner element of an
  upper triangular transformation is an axial rotation wherever the light-front momentum is
  positive.
- `Lorentz.ISL2C.ae_wignerElement_lightFrontBoost_inv_smul_eq_axialRotation` : the same at
  almost every momentum of the massless orbit.
- `Lorentz.ISL2C.wignerElement_lightFrontBoost` : the Wigner element of a light-front boost is
  the identity wherever the light-front momentum is positive.
- `Lorentz.ISL2C.wignerElement_lightFrontBoost_ofSL2C_boostAxis_two` : boosts along the z axis
  leave the light-front spin unchanged.
- `Lorentz.ISL2C.wignerElement_lightFrontBoost_ofSL2C_rotationAxis_two` : a rotation about the z
  axis is its own Wigner element.

## iii. Table of contents

- A. The light-front boost
- B. The light-front boost is the unique light-front boost to each momentum
- C. Wigner elements of upper triangular transformations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (10), the standard Lorentz transformations.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (64),
  the light-front boost of a massive particle in `SL(2, ℂ)`.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E64>. Section 5.3, after equation (123), the
  light-front boosts form a group and their Wigner rotations are the identity.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E123>. [ref: polyzou2012_spin]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 190. For every momentum on the orbit, a matrix of determinant
  one is chosen whose Lorentz transformation brings the reference momentum into that momentum.
  Wigner writes this matrix `a(p)`.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/190>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup Matrix Complex
open scoped Lorentz.Vector

/-!

## A. The light-front boost

-/

/-- The light-front boost of a massless particle. Its reference momentum has energy `E > 0` along
the z axis. `c` is the speed of light. Let `p⁰` be the time component `p (Sum.inl 0)` and `p_x`,
`p_y`, `p_z` the spatial components `p (Sum.inr 0)`, `p (Sum.inr 1)`, `p (Sum.inr 2)`. Where the
light-front momentum `p⁰ + p_z` is positive, the light-front boost at `p` is the upper triangular
matrix `!![s⁻¹, w / s; 0, s]`. Here `s = √(c (p⁰ + p_z) / (2 E))` and
`w = (-p_x + p_y I) c / (2 E)`. Elsewhere, if `p⁰` is positive, it is `!![0, s; -s⁻¹, 0]` with
`s = √(c p⁰ / E)`. On the massless mass shell this covers the particles moving along the negative
z axis. Otherwise it is the identity. -/
noncomputable def lightFrontBoost (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) :
    StandardLorentzTransformation (Vector.masslessMomentum c E 2 : Vector 3) where
  toFun p :=
    if hp : 0 < p (Sum.inl 0) + p (Sum.inr 2) then
      .mk !![((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)⁻¹,
          (-p (Sum.inr 0) + p (Sum.inr 1) * I) * c.val / (2 * E) /
            ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ);
          0, ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)] (by
        have hs : ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by have := c.pos; positivity)).ne'
        rw [det_fin_two_of, mul_zero, sub_zero, inv_mul_cancel₀ hs])
    else if hp' : 0 < p (Sum.inl 0) then
      .mk !![0, ((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ);
          -((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ)⁻¹, 0] (by
        have hs : ((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by have := c.pos; positivity)).ne'
        rw [det_fin_two_of, mul_zero, mul_neg, mul_inv_cancel₀ hs, zero_sub, neg_neg])
    else 1
  smul_eq p hp := by
    rw [← Vector.massShell_zero_eq_orbit_masslessMomentum hE] at hp
    have hpos : 0 < p (Sum.inl 0) := Vector.timeComponent_pos_of_mem_massShell hp
    rw [Subgroup.smul_def, coe_toRestrictedLorentzGroup]
    split_ifs with h1
    · exact Vector.toLorentzGroup_smul_masslessMomentum_eq_of_add_pos hE hp h1 _ rfl rfl
    · exact Vector.toLorentzGroup_smul_masslessMomentum_eq_of_add_nonpos hE hp (not_lt.mp h1) _
        rfl rfl

variable {c : SpeedOfLight} {E : ℝ} (hE : 0 < E) {p : Vector 3}

/-- Where the light-front momentum `p⁰ + p_z` of the four-momentum `p` is positive, the matrix of
the light-front boost is `!![s⁻¹, w / s; 0, s]`. Here `p⁰` is `p (Sum.inl 0)` and `p_x`, `p_y`,
`p_z` are `p (Sum.inr 0)`, `p (Sum.inr 1)`, `p (Sum.inr 2)`. The number `s` is
`√(c (p⁰ + p_z) / (2 E))`, with `E` the energy of the reference momentum and `c` the speed of
light. The entry `w` is `(-p_x + p_y I) c / (2 E)`. -/
lemma coe_lightFrontBoost (hp : 0 < p (Sum.inl 0) + p (Sum.inr 2)) :
    (lightFrontBoost c hE p).1 =
      !![((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)⁻¹,
        (-p (Sum.inr 0) + p (Sum.inr 1) * I) * c.val / (2 * E) /
          ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ);
        0, ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)] := by
  simp only [lightFrontBoost, hp, ↓reduceDIte, SpecialLinearGroup.coe_mk]

/-- Where the light-front momentum `p⁰ + p_z` is not positive but the time component `p⁰` is,
the matrix of the light-front boost is `!![0, s; -s⁻¹, 0]`, with `s = √(c p⁰ / E)`. Here `p⁰` is
`p (Sum.inl 0)` and `p_z` is `p (Sum.inr 2)`, `E` is the energy of the reference momentum and `c`
the speed of light. On the massless mass shell these are the particles moving along the negative
z axis. -/
lemma coe_lightFrontBoost_of_nonpos (hp : p (Sum.inl 0) + p (Sum.inr 2) ≤ 0)
    (hp' : 0 < p (Sum.inl 0)) :
    (lightFrontBoost c hE p).1 =
      !![0, ((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ);
        -((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ)⁻¹, 0] := by
  simp only [lightFrontBoost, not_lt.mpr hp, hp', ↓reduceDIte, SpecialLinearGroup.coe_mk]

/-- Where neither the light-front momentum `p⁰ + p_z` nor the time component `p⁰` is positive,
the light-front boost is the identity. Here `p⁰` is `p (Sum.inl 0)` and `p_z` is
`p (Sum.inr 2)`. Such four-momenta are not on the massless mass shell. -/
lemma lightFrontBoost_eq_one_of_nonpos_of_nonpos (hp : p (Sum.inl 0) + p (Sum.inr 2) ≤ 0)
    (hp' : p (Sum.inl 0) ≤ 0) : lightFrontBoost c hE p = 1 := by
  simp only [lightFrontBoost, not_lt.mpr hp, not_lt.mpr hp', ↓reduceDIte]

/-- The matrix of the light-front boost depends continuously on the four-momentum `p` wherever the
light-front momentum `p⁰ + p_z` is positive. Here `p⁰` is `p (Sum.inl 0)` and `p_z` is
`p (Sum.inr 2)`. On the massless mass shell this leaves out only the particles moving along the
negative z axis. -/
lemma continuousOn_coe_lightFrontBoost :
    ContinuousOn (fun p => (lightFrontBoost c hE p).1)
      {p : Vector 3 | 0 < p (Sum.inl 0) + p (Sum.inr 2)} := by
  have hc := c.pos
  have hp0 : Continuous fun p : Vector 3 => p (Sum.inl 0) + p (Sum.inr 2) :=
    ((Vector.coordCLM _).continuous).add (Vector.coordCLM _).continuous
  have hs : ContinuousOn
      (fun p : Vector 3 => ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ))
      {p : Vector 3 | 0 < p (Sum.inl 0) + p (Sum.inr 2)} :=
    (continuous_ofReal.comp (((continuous_const.mul hp0).div_const _).sqrt)).continuousOn
  have hs0 : ∀ p ∈ {p : Vector 3 | 0 < p (Sum.inl 0) + p (Sum.inr 2)},
      ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ) ≠ 0 := fun p hp =>
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
      have h : 0 < p (Sum.inl 0) + p (Sum.inr 2) := hp; positivity)).ne'
  have hw : Continuous fun p : Vector 3 =>
      (-p (Sum.inr 0) + p (Sum.inr 1) * I) * c.val / (2 * E) :=
    (((continuous_ofReal.comp (Vector.coordCLM _).continuous).neg.add
      ((continuous_ofReal.comp (Vector.coordCLM _).continuous).mul continuous_const)).mul
        continuous_const).div_const _
  refine ContinuousOn.congr (f := fun p => !![
      ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)⁻¹,
      (-p (Sum.inr 0) + p (Sum.inr 1) * I) * c.val / (2 * E) /
        ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ);
      0, ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)]) ?_
    fun p hp => coe_lightFrontBoost hE hp
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hs.inv₀ hs0
  · exact hw.continuousOn.div hs hs0
  · exact continuousOn_const
  · exact hs

/-- Along the massless orbit, the matrix of the light-front boost depends continuously on the
four-momentum at almost every four-momentum `k`. It fails only on the ray along the negative z
axis, which has measure zero. -/
lemma ae_continuousAt_coe_lightFrontBoost :
    ∀ᵐ k : MulAction.orbit (restricted 3) (Vector.masslessMomentum c E 2 : Vector 3)
      ∂Vector.masslessOrbitMeasure
        (Vector.minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
        (Vector.timeComponent_pos_of_mem_massShell (Vector.masslessMomentum_mem_massShell hE 2)),
      ContinuousAt (fun p : MulAction.orbit (restricted 3)
        (Vector.masslessMomentum c E 2 : Vector 3) => (lightFrontBoost c hE p).1) k := by
  filter_upwards [Vector.ae_masslessOrbitMeasure_add_pos _ _ 2] with k hk
  have hp0 : Continuous fun p : Vector 3 => p (Sum.inl 0) + p (Sum.inr 2) :=
    ((Vector.coordCLM _).continuous).add (Vector.coordCLM _).continuous
  exact ((continuousOn_coe_lightFrontBoost hE).continuousAt
    ((isOpen_lt continuous_const hp0).mem_nhds hk)).comp continuous_subtypeVal.continuousAt

/-- The matrix of the light-front boost is a measurable function of the four-momentum. This is
needed to integrate wave functions built with it over the massless orbit. On each of the three
regions of its definition it is given by a measurable formula. -/
lemma measurable_coe_lightFrontBoost : Measurable fun p => (lightFrontBoost c hE p).1 := by
  have h : (fun p => (lightFrontBoost c hE p).1) = fun p : Vector 3 =>
      if 0 < p (Sum.inl 0) + p (Sum.inr 2) then
        !![((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)⁻¹,
          (-p (Sum.inr 0) + p (Sum.inr 1) * I) * c.val / (2 * E) /
            ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ);
          0, ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)]
      else if 0 < p (Sum.inl 0) then
        !![0, ((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ);
          -((√(c.val * p (Sum.inl 0) / E) : ℝ) : ℂ)⁻¹, 0]
      else 1 := by
    funext p
    split_ifs with h1 h2
    · exact coe_lightFrontBoost hE h1
    · exact coe_lightFrontBoost_of_nonpos hE (not_lt.mp h1) h2
    · rw [lightFrontBoost_eq_one_of_nonpos_of_nonpos hE (not_lt.mp h1) (not_lt.mp h2),
        SpecialLinearGroup.coe_one]
  have hcoord (μ : Fin 1 ⊕ Fin 3) : Measurable fun p : Vector 3 => p μ :=
    (Vector.coordCLM μ).continuous.measurable
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const ((hcoord _).add (hcoord _)))
    (by fun_prop) (Measurable.ite (measurableSet_lt measurable_const (hcoord _)) (by fun_prop)
      measurable_const)

/-!

## B. The light-front boost is the unique light-front boost to each momentum

-/

/-- Let `A` be a light-front boost: an upper triangular `SL(2, ℂ)` matrix whose bottom-right entry
is a positive real number `r`. Then the light-front boost at the four-momentum
`toLorentzGroup A • masslessMomentum c E 2` is `A` itself. Here `masslessMomentum c E 2` is the
reference momentum of energy `E` along the z axis. `c` is the speed of light. So the light-front
boost at a four-momentum is the only light-front boost that takes the reference momentum to it. -/
lemma lightFrontBoost_toLorentzGroup_smul_masslessMomentum {A : SL(2, ℂ)} (h10 : A.1 1 0 = 0)
    {r : ℝ} (hr : 0 < r) (h11 : A.1 1 1 = r) :
    lightFrontBoost c hE (toLorentzGroup A • Vector.masslessMomentum c E 2) = A := by
  have hc := c.pos
  set p := toLorentzGroup A • (Vector.masslessMomentum c E 2 : Vector 3)
  obtain ⟨hplus, -, hw⟩ := (Vector.toLorentzGroup_smul_masslessMomentum_eq_iff A p).mp rfl
  rw [h11, norm_real, Real.norm_eq_abs, abs_of_pos hr] at hplus
  rw [h11, Complex.star_def, conj_ofReal] at hw
  have hs : √(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) = r := by
    rw [← hplus, show c.val * (2 * (E / c.val) * r ^ 2) / (2 * E) = r ^ 2 by field_simp,
      Real.sqrt_sq hr.le]
  have hdet : A.1 0 0 * r = 1 := by
    have h := A.2
    rwa [det_fin_two, h10, h11, mul_zero, sub_zero] at h
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hcC : (c.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  refine Subtype.ext ?_
  rw [coe_lightFrontBoost hE (by rw [← hplus]; positivity), hs]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_zero, empty_val',
      cons_val_fin_one]
    exact (eq_inv_of_mul_eq_one_left hdet).symm
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_one,
      cons_val_zero, empty_val', cons_val_fin_one, ← hw]
    push_cast
    field_simp
  · simp [h10]
  · simp [h11]

/-- The light-front boost at the reference momentum `masslessMomentum c E 2` is the identity. This
momentum has energy `E` along the z axis, and `c` is the speed of light. A particle with the
reference momentum needs no boost. -/
@[simp]
lemma lightFrontBoost_masslessMomentum_self :
    lightFrontBoost c hE (Vector.masslessMomentum c E 2) = 1 := by
  simpa using lightFrontBoost_toLorentzGroup_smul_masslessMomentum hE (A := 1) (by simp)
    one_pos (by simp)

/-!

## C. Wigner elements of upper triangular transformations

-/

/-- Let `g` be a Poincaré transformation whose Lorentz part is upper triangular in `SL(2, ℂ)`.
Write its bottom-right entry as a positive real number `r` times a phase `w`. Take the light-front
boosts as the standard transformations. Let `p` be a four-momentum on the massless mass shell
whose light-front momentum `p⁰ + p_z` is positive. Here `p⁰` is `p (Sum.inl 0)` and `p_z` is
`p (Sum.inr 2)`. Then the Wigner element of `g` at `p` is the axial rotation of the phase `w`. It
lifts a rotation about the z axis, the same at every such momentum. So these transformations
change the light-front spin of a massless particle only by a rotation about the direction of the
reference momentum. -/
lemma wignerElement_lightFrontBoost_eq_axialRotation {g : ISL2C} (h10 : g.lorentz.1 1 0 = 0)
    {r : ℝ} (hr : 0 < r) (w : Circle) (h11 : g.lorentz.1 1 1 = r * w)
    (hp : p ∈ Vector.massShell c 0) (hp' : 0 < p (Sum.inl 0) + p (Sum.inr 2)) :
    wignerElement (lightFrontBoost c hE) g p = (Vector.axialRotation c hE.ne' w).1 := by
  set s := √(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E))
  have hs : 0 < s := Real.sqrt_pos.mpr (by have := c.pos; positivity)
  have hL := coe_lightFrontBoost (c := c) hE hp'
  have hww : (w : ℂ) * starRingEnd ℂ (w : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hR : ((Vector.axialRotation c hE.ne' w).1⁻¹ : SL(2, ℂ)).1 =
      !![(w : ℂ), 0; 0, star (w : ℂ)] := by
    rw [SpecialLinearGroup.coe_inv, Vector.axialRotation_val, adjugate_fin_two_of]
    simp
  have hM10 : (g.lorentz * lightFrontBoost c hE p * (Vector.axialRotation c hE.ne' w).1⁻¹).1 1 0
      = 0 := by
    simp [SpecialLinearGroup.coe_mul, hL, hR, Matrix.mul_apply, h10]
  have hM11 : (g.lorentz * lightFrontBoost c hE p * (Vector.axialRotation c hE.ne' w).1⁻¹).1 1 1
      = ((r * s : ℝ) : ℂ) := by
    simp only [SpecialLinearGroup.coe_mul, hL, hR, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, zero_mul, mul_zero, zero_add, add_zero, RCLike.star_def, ofReal_mul, s]
    linear_combination (r : ℂ) * ((√(c.val * (p (Sum.inl 0) + p (Sum.inr 2)) / (2 * E)) : ℝ) : ℂ)
      * hww
  have hgp : momentumAction.smul g p =
      toLorentzGroup (g.lorentz * lightFrontBoost c hE p * (Vector.axialRotation c hE.ne' w).1⁻¹)
        • Vector.masslessMomentum c E 2 := by
    rw [map_mul, mul_smul, toLorentzGroup_smul_eq_of_mem_comap_stabilizer
      (inv_mem (Vector.axialRotation c hE.ne' w).2), map_mul, mul_smul,
      (lightFrontBoost c hE).toLorentzGroup_smul_eq
      (by rwa [← Vector.massShell_zero_eq_orbit_masslessMomentum hE]),
      momentumAction_smul, Subgroup.smul_def, coe_toRestrictedLorentzGroup]
  rw [wignerElement_eq_iff, hgp,
    lightFrontBoost_toLorentzGroup_smul_masslessMomentum hE hM10 (mul_pos hr hs) hM11]

/-- Let `g` be a Poincaré transformation whose Lorentz part is upper triangular in `SL(2, ℂ)`,
with bottom-right entry a positive real number `r` times a phase `w`. Then at almost every
momentum `k` of the massless orbit, the Wigner element of `g` at the momentum that `g` moves to
`k` is the axial rotation of `w`. -/
lemma ae_wignerElement_lightFrontBoost_inv_smul_eq_axialRotation {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (w : Circle) (h11 : g.lorentz.1 1 1 = r * w) :
    ∀ᵐ k : MulAction.orbit (restricted 3) (Vector.masslessMomentum c E 2 : Vector 3)
      ∂Vector.masslessOrbitMeasure
        (Vector.minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
        (Vector.timeComponent_pos_of_mem_massShell (Vector.masslessMomentum_mem_massShell hE 2)),
      wignerElement (lightFrontBoost c hE) g ((toRestrictedLorentzGroup g⁻¹.lorentz • k :
        MulAction.orbit (restricted 3) (Vector.masslessMomentum c E 2 : Vector 3)) : Vector 3) =
        (Vector.axialRotation c hE.ne' w).1 := by
  filter_upwards [(MeasureTheory.measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz)
    _).quasiMeasurePreserving.ae (Vector.ae_masslessOrbitMeasure_add_pos _ _ 2)] with k hk
  refine wignerElement_lightFrontBoost_eq_axialRotation hE h10 hr w h11 ?_ hk
  rw [Vector.massShell_zero_eq_orbit_masslessMomentum hE]
  exact (toRestrictedLorentzGroup g⁻¹.lorentz • k).2

/-- Let `g` be a Poincaré transformation whose Lorentz part is a light-front boost: an upper
triangular `SL(2, ℂ)` matrix whose bottom-right entry is a positive real number `r`. Take the
light-front boosts as the standard transformations. Let `p` be a four-momentum on the massless
mass shell whose light-front momentum `p⁰ + p_z` is positive. Here `p⁰` is `p (Sum.inl 0)` and
`p_z` is `p (Sum.inr 2)`. Then the Wigner element of `g` at `p` is the identity. So light-front
boosts leave the light-front spin of a massless particle unchanged. -/
lemma wignerElement_lightFrontBoost {g : ISL2C} (h10 : g.lorentz.1 1 0 = 0) {r : ℝ}
    (hr : 0 < r) (h11 : g.lorentz.1 1 1 = r) (hp : p ∈ Vector.massShell c 0)
    (hp' : 0 < p (Sum.inl 0) + p (Sum.inr 2)) :
    wignerElement (lightFrontBoost c hE) g p = 1 := by
  rw [wignerElement_lightFrontBoost_eq_axialRotation hE h10 hr 1 (by rw [h11, Circle.coe_one,
    mul_one]) hp hp', map_one, OneMemClass.coe_one]

/-- Take the light-front boosts as the standard transformations. Consider a boost along the z axis.
Its lift is Physlib's `SL2C.boostAxis 2 t`, the diagonal matrix `diag(t, t⁻¹)`. For `t > 0` its
rapidity is `2 log t`. This boost has the identity as its Wigner element. This holds at every
four-momentum `p` on the massless mass shell whose light-front momentum `p⁰ + p_z` is positive.
Here `p⁰` is `p (Sum.inl 0)` and `p_z` is `p (Sum.inr 2)`. So boosts along the z axis leave the
light-front spin unchanged. -/
lemma wignerElement_lightFrontBoost_ofSL2C_boostAxis_two {t : ℝ} (ht : 0 < t)
    (hp : p ∈ Vector.massShell c 0) (hp' : 0 < p (Sum.inl 0) + p (Sum.inr 2)) :
    wignerElement (lightFrontBoost c hE) (ofSL2C (SL2C.boostAxis 2 t ht.ne')) p = 1 :=
  wignerElement_lightFrontBoost hE (by simp) (inv_pos.mpr ht) (by simp) hp hp'

/-- Take the light-front boosts as the standard transformations. Consider the rotation by the
angle `θ` about the z axis. Its lift is Physlib's `SL2C.rotationAxis 2 θ`. Its Wigner element is
this rotation itself. This holds at every four-momentum `p` on the massless mass shell whose
light-front momentum `p⁰ + p_z` is positive. Here `p⁰` is `p (Sum.inl 0)` and `p_z` is
`p (Sum.inr 2)`. So a rotation about the z axis turns the light-front spin of every such
massless particle by the same angle, whatever its direction of motion. -/
lemma wignerElement_lightFrontBoost_ofSL2C_rotationAxis_two (θ : ℝ)
    (hp : p ∈ Vector.massShell c 0) (hp' : 0 < p (Sum.inl 0) + p (Sum.inr 2)) :
    wignerElement (lightFrontBoost c hE) (ofSL2C (rotationAxis 2 θ)) p = rotationAxis 2 θ := by
  rw [wignerElement_lightFrontBoost_eq_axialRotation hE
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_zero]) one_pos (Circle.exp (θ / 2))
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_one, ofReal_one, one_mul, Circle.coe_exp])
    hp hp',
    Vector.axialRotation_circleExp_eq_rotationAxis]

end Lorentz.ISL2C
