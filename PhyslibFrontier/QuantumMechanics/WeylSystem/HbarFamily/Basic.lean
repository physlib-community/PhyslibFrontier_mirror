/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.LinearObservable
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# Weyl systems with Planck's constant as a parameter, and their classical limit

## i. Overview

Quantum and classical physics differ in whether observables commute. In a classical theory the
observables are functions on phase space, and they all commute. In quantum theory, the Weyl
operators of two phase-space vectors `x` and `y` fail to commute by a phase set by Planck's
constant `ℏ`. In the classical limit `ℏ → 0` this phase goes away.

To take the limit we treat `ℏ` as a real parameter. A `WeylSystem.HbarFamily` gives, for each value
of `ℏ`, Weyl operators `W ℏ x` for the form `ℏω`. They satisfy the Weyl relations with Planck's
constant, `W ℏ x * W ℏ y = e^{-iℏω(x, y)/2} W ℏ (x + y)` (Hall, Section 14.2). In terms of field
operators, `W ℏ x = e^{iA(x)}` with `[A(x), A(y)] = iℏω(x, y)`. At the physical value
`Constants.ℏ` the family gives the quantum theory. Letting `ℏ` go to zero gives its classical limit.

The phase space `V` can be that of a particle, for quantum mechanics. It can also be the space of
test functions of a free field, for quantum field theory. So the results here hold for both.

The classical limit appears in two ways.
- The commutator `W ℏ x * W ℏ y - W ℏ y * W ℏ x = -2i sin(ℏω(x, y)/2) W ℏ (x + y)`
  (`WeylSystem.apply_mul_apply_sub_apply_mul_apply`) tends to zero. The group commutator
  `W ℏ x * W ℏ y * W ℏ (-x) * W ℏ (-y) = e^{-iℏω(x, y)}`
  (`WeylSystem.apply_mul_apply_mul_apply_neg_mul_apply_neg`) tends to one. In the limit all Weyl
  operators commute, as classical observables do. At `ℏ = 0` they commute exactly
  (`WeylSystem.commute_apply_of_eq_zero`).
- Dirac's correspondence: the commutator divided by `iℏ` tends to the Poisson bracket. The
  classical counterpart of the field operator `A(x)` is a linear observable `A_cl(x)` on phase
  space, with Poisson brackets `{A_cl(x), A_cl(y)} = ω(x, y)`. The counterpart of `W ℏ x` is the
  plane wave `e^{iA_cl(x)}`. By the chain rule, the plane waves have the Poisson bracket
  `{e^{iA_cl(x)}, e^{iA_cl(y)}} = -ω(x, y) e^{iA_cl(x + y)}`. In the same way,
  `(iℏ)⁻¹ (W ℏ x * W ℏ y - W ℏ y * W ℏ x)` tends to `-ω(x, y) W ℏ (x + y)` in norm
  (Hall, Section 13.1).

For a particle in `n` dimensions, `ω` is the standard symplectic form `Space.symplecticForm n` on
`Space n × Space n`. A vector `x = (a, b)` there gives the field operator `A(x) = a·Q + b·P` and
the linear observable `A_cl(x) = ⟪a, q⟫ + ⟪b, p⟫` (`ClassicalMechanics.linearObservable`). Its
Poisson brackets are `ClassicalMechanics.poissonBracket_linearObservable`. So in this case Dirac's
correspondence can be stated with Physlib's Poisson bracket.

The plane-wave bracket is `ClassicalMechanics.complexPoissonBracket_exp_linearObservable`.
It uses the complex bilinear extension of Physlib's real Poisson bracket.

States have a classical limit too. Take a quasi-free state whose fluctuations are proportional to
`ℏ`, and displace it to a point of phase space. As `ℏ → 0` it tends to the classical state at that
point, see `WeylSystem.HbarFamily.displacedState`. An example of a family is the Schrödinger
representation with Planck's constant, `WeylSystem.HbarFamily.schrodingerRepresentation`.

## ii. Key results

- `WeylSystem.HbarFamily` : Weyl operators `W ℏ x` for the form `ℏω`, for every value of `ℏ`.
- `WeylSystem.HbarFamily.tendsto_norm_apply_mul_apply_sub_apply_mul_apply` : the commutators tend
  to zero as `ℏ → 0`.
- `WeylSystem.HbarFamily.tendsto_apply_mul_apply_mul_apply_neg_mul_apply_neg` : the group
  commutators tend to one as `ℏ → 0`.
- `WeylSystem.HbarFamily.dirac_correspondence` : Dirac's correspondence,
  `(iℏ)⁻¹ (W ℏ x * W ℏ y - W ℏ y * W ℏ x)` tends to `-ω(x, y) W ℏ (x + y)` as `ℏ → 0`.
- `WeylSystem.HbarFamily.dirac_correspondence_poissonBracket` : the same for a particle in `n`
  dimensions, with `ω(x, y)` the Poisson bracket `{A_cl(x), A_cl(y)}` of linear observables.

## iii. Table of contents

- A. Families of Weyl systems with Planck's constant
- B. Commutation in the limit `ℏ → 0`
- C. Dirac's correspondence
- D. Dirac's correspondence for a particle

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21 (commutators
  correspond to `iℏ` times Poisson brackets). [ref: dirac_principles_1958]
* N. P. Landsman, Between classical and quantum, Section 4.3, equation (4.25) (as `ℏ → 0`,
  commutators divided by `iℏ` tend in norm to quantized Poisson brackets, up to the sign convention
  for the bracket). A footnote there credits the analogy to Dirac.
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S4.E25. [ref: landsman_2005]
* B. C. Hall, Quantum Theory for Mathematicians, Section 13.1 (Dirac's condition that commutators
  divided by `iℏ` correspond to Poisson brackets) and Section 14.2 (the Weyl relations with
  Planck's constant). [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex Filter Topology

/-!

## A. Families of Weyl systems with Planck's constant

-/

/-- The real vector space of phase-space labels for a Weyl system. The symplectic form
is supplied separately. -/
@[variable_alias]
structure PhaseSpace (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- A quantum theory with Planck's constant `ℏ` as a real parameter. For every value of `ℏ` it gives
a Weyl system `W ℏ` for the form `ℏω`, all valued in the same algebra `A`. Its Weyl operators
`W ℏ x` satisfy `W ℏ x * W ℏ y = e^{-iℏω(x, y)/2} W ℏ (x + y)`. At `ℏ = Constants.ℏ` this is the
quantum theory, and the limit `ℏ → 0` is its classical limit. -/
structure HbarFamily {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)
    (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- The Weyl system `W ℏ` for the form `ℏω`, at the value `ℏ` of Planck's constant. -/
  toWeylSystem : ∀ ℏ : ℝ, WeylSystem (ℏ • ω) A

namespace HbarFamily

variable? {V : Type*} [PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {ω : LinearMap.BilinForm ℝ V}
  {𝒜 : Type*} [CStarAlgebra 𝒜]

/-- The family is used as a function of Planck's constant: `W ℏ` is its Weyl system at `ℏ`. -/
instance {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    CoeFun (HbarFamily ω A) (fun _ => ∀ ℏ : ℝ, WeylSystem (ℏ • ω) A) :=
  ⟨fun W => W.toWeylSystem⟩

/-!

## B. Commutation in the limit `ℏ → 0`

In a C*-algebra the norm measures the size of an operator. Each Weyl operator has norm at most one.
So the norm of a number times a Weyl operator is at most the size of the number
(`WeylSystem.norm_smul_apply_le`).

-/

/-- In the classical limit `ℏ → 0` the commutator `W ℏ x * W ℏ y - W ℏ y * W ℏ x` of two Weyl
operators tends to zero in norm. So in the limit all Weyl operators commute, as classical
observables do. -/
lemma tendsto_norm_apply_mul_apply_sub_apply_mul_apply (hω : ω.IsAlt) (W : HbarFamily ω 𝒜)
    (x y : V) :
    Tendsto (fun ℏ : ℝ => ‖W ℏ x * W ℏ y - W ℏ y * W ℏ x‖) (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun ℏ : ℝ => ‖-(2 * I) * sin (((ℏ • ω) x y : ℝ) / 2)‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun ℏ : ℝ => ‖-(2 * I) * sin (((ℏ • ω) x y : ℝ) / 2)‖ := by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    simpa using this.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ℏ => ?_) hc
  rw [(W ℏ).apply_mul_apply_sub_apply_mul_apply (hω.smul ℏ)]
  exact (W ℏ).norm_smul_apply_le (hω.smul ℏ) _ _

/-- In the classical limit `ℏ → 0` the group commutator `W ℏ x * W ℏ y * W ℏ (-x) * W ℏ (-y)` of
two Weyl operators tends to the identity. Going around the loop `x, y, -x, -y` in phase space
gives the phase `e^{-iℏω(x, y)}`, which tends to one. -/
lemma tendsto_apply_mul_apply_mul_apply_neg_mul_apply_neg (hω : ω.IsAlt) (W : HbarFamily ω 𝒜)
    (x y : V) :
    Tendsto (fun ℏ : ℝ => W ℏ x * W ℏ y * W ℏ (-x) * W ℏ (-y)) (𝓝 0) (𝓝 1) := by
  have h : (fun ℏ : ℝ => W ℏ x * W ℏ y * W ℏ (-x) * W ℏ (-y)) =
      fun ℏ : ℝ => exp (-(I * ((ℏ * ω x y : ℝ) : ℂ))) • (1 : 𝒜) := by
    funext ℏ
    rw [(W ℏ).apply_mul_apply_mul_apply_neg_mul_apply_neg (hω.smul ℏ)]
    simp
  rw [h]
  have hc : Continuous fun ℏ : ℝ => exp (-(I * ((ℏ * ω x y : ℝ) : ℂ))) • (1 : 𝒜) := by
    fun_prop
  simpa using hc.tendsto 0

/-!

## C. Dirac's correspondence

-/

/-- Dirac's correspondence between commutators and Poisson brackets, for Weyl operators. As
`ℏ → 0`, the commutator divided by `iℏ` tends in norm to `-ω(x, y) W ℏ (x + y)`, that is
`(iℏ)⁻¹ (W ℏ x * W ℏ y - W ℏ y * W ℏ x) + ω(x, y) W ℏ (x + y) → 0`. This matches the Poisson bracket
`{e^{iA_cl(x)}, e^{iA_cl(y)}} = -ω(x, y) e^{iA_cl(x + y)}` of the classical plane waves, for linear
observables with `{A_cl(x), A_cl(y)} = ω(x, y)`. The correspondence is due to Dirac (The
Principles of Quantum Mechanics, section 21). -/
lemma dirac_correspondence (hω : ω.IsAlt) (W : HbarFamily ω 𝒜) (x y : V) :
    Tendsto (fun ℏ : ℝ =>
        ‖(I * ℏ)⁻¹ • (W ℏ x * W ℏ y - W ℏ y * W ℏ x) + (ω x y : ℂ) • W ℏ (x + y)‖)
      (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun ℏ : ℝ => 2 * Real.sin (ℏ * ω x y / 2)) (ω x y) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (ω x y)).div_const 2 |>.sin.const_mul 2
    simpa [mul_div_assoc', mul_comm] using this
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have h₁ : Tendsto (fun ℏ : ℝ => ω x y - 2 * Real.sin (ℏ * ω x y / 2) / ℏ) (𝓝[≠] 0)
      (𝓝 0) := by
    have := (tendsto_const_nhds (x := ω x y)).sub hs
    simpa [slope_def_field] using this
  have hc := h₁.norm
  rw [norm_zero] at hc
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ℏ => ?_) hc
  rw [(W ℏ).apply_mul_apply_sub_apply_mul_apply (hω.smul ℏ), smul_smul, ← add_smul]
  have hcoef : (I * ℏ)⁻¹ * (-(2 * I) * sin (((ℏ • ω) x y : ℝ) / 2)) + (ω x y : ℂ) =
      ((ω x y - 2 * Real.sin (ℏ * ω x y / 2) / ℏ : ℝ) : ℂ) := by
    rcases eq_or_ne ℏ 0 with rfl | hℏ
    · simp
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
  rw [hcoef, ← Complex.norm_real]
  exact (W ℏ).norm_smul_apply_le (hω.smul ℏ) _ _

/-!

## D. Dirac's correspondence for a particle

-/

/-- Dirac's correspondence between commutators and Poisson brackets, for the Weyl operators of a
particle in `n` dimensions. Take Weyl systems `W ℏ` for the form `ℏ • Space.symplecticForm n` on
`Space n × Space n`, one for each value of Planck's constant `ℏ`. The classical counterpart of
`W ℏ x` is the plane wave `e^{i linearObservable x}` of the linear observable `linearObservable x`.
As `ℏ → 0`, `(iℏ)⁻¹ (W ℏ x * W ℏ y - W ℏ y * W ℏ x)` tends in norm to
`-poissonBracket (linearObservable x) (linearObservable y) p q • W ℏ (x + y)`. The Poisson bracket
is evaluated at a phase-space point `(p, q)`, but it is the same at every point. The correspondence
is due to Dirac (The Principles of Quantum Mechanics, section 21). -/
lemma dirac_correspondence_poissonBracket
    {n : ℕ} (W : HbarFamily (Space.symplecticForm n) 𝒜)
    (x y : Space n × Space n) (p q : Space n) :
    Tendsto (fun ℏ : ℝ => ‖(I * ℏ)⁻¹ • (W ℏ x * W ℏ y - W ℏ y * W ℏ x) +
        (ClassicalMechanics.poissonBracket (ClassicalMechanics.linearObservable x)
          (ClassicalMechanics.linearObservable y) p q : ℂ) • W ℏ (x + y)‖)
      (𝓝[≠] 0) (𝓝 0) := by
  simpa using dirac_correspondence (Space.symplecticForm_isAlt n) W x y

end HbarFamily

end WeylSystem

end QuantumMechanics
