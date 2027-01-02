/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.Basic
public import PhyslibFrontier.Relativity.Fermions.Dirac.TimeReversal
public import PhyslibFrontier.SpaceAndTime.SpaceTime.PlaneWave
/-!

# The Dirac operator

## i. Overview

A free spin-1/2 field `ψ` on spacetime, with values in the Dirac spinors, obeys the Dirac equation
`i ℏ γ^μ ∂_μ ψ = m c ψ`. Here `ℏ` is the reduced Planck constant, `m` the mass and `c` the speed of
light. The `γ^μ` are Physlib's upper-index gamma matrices `Fermion.Dirac.gamma μ`, and `∂_μ` is
the derivative along the spacetime coordinate `μ`. The left side is the Dirac operator
`Fermion.Dirac.diracOperator ℏ ψ`. Dirac introduced the equation in 1928, as the relativistic wave
equation of the electron.

Physlib's Dirac spinors carry no topology. So the derivative of a spinor field is taken component
by component in the chiral basis `Fermion.Dirac.chiralBasis`. For a field that is a complex scalar
field times a constant spinor, this is the derivative of the scalar field times the spinor.

A plane wave `planeWave ℏ k` of four-momentum `k`, times a constant spinor `u`, is the simplest
such field. Each derivative `i ℏ ∂_μ` multiplies the plane wave by the covariant component of `k`.
So the Dirac operator sends this field to the plane wave times `k̸ u`, where the slash `k̸` is
`Fermion.Dirac.gammaMatrix k`. The field solves the Dirac equation exactly when `k̸ u = m c u`,
that is, when `u` is in `Fermion.Dirac.momentumSpaceSolutions c m k`. This links the position-space
Dirac equation to the momentum-space solutions, which carry the spin states of a massive spin-1/2
particle. Finite superpositions of such plane waves, all with the same mass, again solve the Dirac
equation.

The Dirac equation is Lorentz covariant. Take an `SL(2, ℂ)` matrix `A` with Lorentz
transformation `Λ`, which is `Lorentz.SL2C.toLorentzGroup A`. A spinor field `ψ` is transformed to
the field with value `rep A (ψ (Λ⁻¹ • x))` at the event `x`. The Dirac operator of the transformed
field is the transform of the Dirac operator of `ψ`. So a Lorentz transform of a solution is again
a solution. The proof uses the chain rule and the covariance of the gamma matrices,
`Fermion.Dirac.rep_mul_gamma`.

Applying the Dirac operator twice gives `-ℏ ^ 2` times the d'Alembertian `SpaceTime.dAlembertian`,
taken in the chiral components. This uses the anticommutation relations of the gamma matrices.
So each chiral component of a solution of the Dirac equation solves the Klein–Gordon equation for
the same mass. This is how the Dirac equation describes particles with the relativistic relation
between energy, momentum and mass.

Charge conjugation `Fermion.Dirac.chargeConjugation` acts on spinor fields value by value. It is
antilinear and anticommutes with each gamma matrix, so it commutes with the Dirac operator
`i ℏ γ^μ ∂_μ`. Hence the charge conjugate of a solution of the Dirac equation solves the same
equation, with the same mass. A plane wave of reversed four-momentum `-k` times a
spinor `u` solves the Dirac equation for the mass `m` exactly when `u` is in
`Fermion.Dirac.momentumSpaceSolutions c (-m) k`. This equivalence holds for any four-momentum `k`.
When `k` lies on the positive-energy mass shell and `ℏ` is positive, the reversed wave has
negative frequency and describes an antiparticle.

The free Dirac equation is also invariant under parity and time reversal, which are not in the
restricted Lorentz group. Parity applies the time gamma matrix `γ⁰`, which is `gamma (Sum.inl 0)`,
to the field at the event reflected in space, `LorentzGroup.parity • x`. The matrix `γ⁰` commutes
with itself and anticommutes with each spatial gamma matrix `γ^i`, and the reflection reverses the
sign of each spatial derivative. So the Dirac operator commutes with parity. Time reversal takes
the field at the event reflected in time, `-(LorentzGroup.parity • x)`, and applies the antilinear
map `Fermion.Dirac.timeReversal`. That map is charge conjugation, then the chirality `γ⁵`, which is
`gamma5`, and then `γ⁰`. The Dirac operator commutes with time reversal too. So the parity and the
time reversal of a solution of the Dirac equation are again solutions, for the same mass.

## ii. Key results

- `Fermion.Dirac.diracOperator` : the Dirac operator `i ℏ γ^μ ∂_μ` on spinor fields.
- `Fermion.Dirac.diracOperator_add`, `Fermion.Dirac.diracOperator_const_smul` : the Dirac operator
  is linear on fields with differentiable chiral components.
- `Fermion.Dirac.diracOperator_sum_smul` : the Dirac operator on a finite sum of scalar fields
  times constant spinors.
- `Fermion.Dirac.diracOperator_planeWave_smul` : the Dirac operator on a plane wave times a
  spinor `u` is the plane wave times `k̸ u`.
- `Fermion.Dirac.diracOperator_planeWave_smul_eq_iff` : a plane wave times a spinor solves the
  Dirac equation exactly when the spinor solves it in momentum space.
- `Fermion.Dirac.diracOperator_sum_planeWave_smul_eq_smul` : finite superpositions of plane-wave
  solutions of the same mass solve the Dirac equation.
- `Fermion.Dirac.diracOperator_planeWave_neg_smul_eq_iff` : a plane wave of the reversed
  four-momentum times a spinor solves the Dirac equation exactly when the spinor solves it in
  momentum space with the opposite sign of the mass.
- `Fermion.Dirac.diracOperator_sum_planeWave_neg_smul_eq_smul` : a finite superposition of plane
  waves of the reversed four-momenta `-k i` solves the Dirac equation for the mass `m` when each
  spinor amplitude solves the momentum-space equation at `k i` with the mass parameter `-m`.
- `Fermion.Dirac.diracOperator_rep_apply` : Lorentz covariance of the Dirac operator.
- `Fermion.Dirac.diracOperator_rep_apply_eq_smul` : a Lorentz transform of a solution of the
  Dirac equation is again a solution.
- `Fermion.Dirac.diracOperator_diracOperator_apply` : the square of the Dirac operator is `-ℏ ^ 2`
  times the d'Alembertian.
- `Fermion.Dirac.dAlembertian_eq_of_diracOperator_eq_smul` : the chiral components of a solution
  of the Dirac equation solve the Klein–Gordon equation.
- `Fermion.Dirac.diracOperator_chargeConjugation` : the Dirac operator commutes with charge
  conjugation of fields.
- `Fermion.Dirac.diracOperator_chargeConjugation_eq_smul` : the charge conjugate of a solution of
  the Dirac equation is a solution for the same mass.
- `Fermion.Dirac.diracOperator_gamma_inl_zero_parity_smul` : the Dirac operator commutes with
  parity of fields.
- `Fermion.Dirac.diracOperator_gamma_inl_zero_parity_smul_eq_smul` : parity of a solution of the
  Dirac equation is a solution for the same mass.
- `Fermion.Dirac.diracOperator_gamma5` : the Dirac operator anticommutes with the chirality.
- `Fermion.Dirac.diracOperator_comp_neg` : reversing every spacetime coordinate reverses the sign
  of the Dirac operator.
- `Fermion.Dirac.diracOperator_timeReversal` : the Dirac operator commutes with time reversal of
  fields.
- `Fermion.Dirac.diracOperator_timeReversal_eq_smul` : time reversal of a solution of the Dirac
  equation is a solution for the same mass.

## iii. Table of contents

- A. The Dirac operator
- B. Linearity
- C. Scalar fields times constant spinors
- D. Plane waves and the Dirac equation
- E. Lorentz covariance
- F. The Klein–Gordon equation for Dirac fields
- G. Charge conjugation of Dirac fields
- H. Parity and time reversal of Dirac fields

## iv. References

* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  section 2, for the original form of the Dirac equation. Equation (4), on p. 613, is its first
  form for no field, and equation (9), on p. 615, gives it with explicit matrices. In the
  publisher's PDF, p. 613 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=4> and p. 615 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6>.
  [ref: dirac_1928]
* Wikipedia, Dirac equation, sections Covariant formulation, Lorentz transformations and Plane
  wave solutions, for the Dirac operator, its Lorentz covariance and its plane-wave solutions.
  <https://en.wikipedia.org/wiki/Dirac_equation#Covariant_formulation>,
  <https://en.wikipedia.org/wiki/Dirac_equation#Lorentz_transformations>,
  <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>. The section Plane wave
  solutions also derives the Klein–Gordon equation for each component of a solution.
  [ref: wikipedia_dirac_equation]
* Steane, An introduction to spinors, section VI.A, for reading the Dirac equation in momentum
  space as an equation for plane waves. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>.
  [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, sections 3.2 and 3.3, for the
  Dirac equation with the mostly minus metric, its Lorentz covariance, the Klein–Gordon equation
  as its consequence, and its plane-wave solutions. Section 3.3 also gives the negative-frequency
  solutions `v(p) e^{+i p·x}`, and section 3.6 charge conjugation of the Dirac field.
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, C-symmetry, section Charge conjugation for Dirac fields, for the
  charge conjugate of a solution of the Dirac equation solving the Dirac equation with the
  opposite charge, so the same equation for a free field.
  <https://en.wikipedia.org/wiki/C-symmetry#Charge_conjugation_for_Dirac_fields>.
  [ref: wikipedia_c_symmetry]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for parity and time
  reversal of the Dirac field, built from the time gamma matrix and, for time reversal, complex
  conjugation, and the invariance of the free Dirac equation under both. [ref: peskin_schroeder_qft]
* Wikipedia contributors, T-symmetry, section Formal notation, for time reversal of a spinor field
  as an antilinear map, which includes complex conjugation.
  <https://en.wikipedia.org/wiki/T-symmetry#Formal_notation>. [ref: wikipedia_t_symmetry]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups SpaceTime
open scoped Lorentz.Vector

/-!

## A. The Dirac operator

-/

/-- The Dirac operator `i ℏ γ^μ ∂_μ` acting on a Dirac spinor field on spacetime, with `ℏ` the
reduced Planck constant. The `γ^μ` are the upper-index gamma matrices `gamma μ`. Physlib's Dirac
spinors carry no topology, so the derivative `∂_μ` of the field is taken component by component
in the chiral basis. A spinor field solves the Dirac equation for a given mass when its Dirac
operator is the product of the mass and the speed of light times the field. -/
noncomputable def diracOperator (ℏ : ℝ) (ψ : SpaceTime 3 → Dirac) : SpaceTime 3 → Dirac :=
  fun x => (Complex.I * ℏ) • ∑ μ, gamma μ
    (chiralBasis.equivFun.symm (∂_ μ (fun y => chiralBasis.equivFun (ψ y)) x))

variable (ℏ : ℝ)

/-- The Dirac operator at an event, with `ℏ` the reduced Planck constant. It is `i ℏ` times the
sum over the coordinates `μ` of `gamma μ` applied to the derivative of the field along `μ`, taken
in the chiral components. -/
lemma diracOperator_apply (ψ : SpaceTime 3 → Dirac) (x : SpaceTime 3) :
    diracOperator ℏ ψ x = (Complex.I * ℏ) • ∑ μ, gamma μ
      (chiralBasis.equivFun.symm (∂_ μ (fun y => chiralBasis.equivFun (ψ y)) x)) := rfl

/-!

## B. Linearity

-/

/-- The Dirac operator of the sum of two spinor fields is the sum of their Dirac operators. Here
`ℏ` is the reduced Planck constant. The chiral components of both fields must be
differentiable. -/
lemma diracOperator_add {ψ φ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y)))
    (hφ : Differentiable ℝ (fun y => chiralBasis.equivFun (φ y))) :
    diracOperator ℏ (ψ + φ) = diracOperator ℏ ψ + diracOperator ℏ φ := by
  funext x
  have h : (fun y => chiralBasis.equivFun ((ψ + φ) y)) =
      (fun y => chiralBasis.equivFun (ψ y)) + fun y => chiralBasis.equivFun (φ y) := by
    funext y
    simp
  rw [Pi.add_apply, diracOperator_apply, diracOperator_apply, diracOperator_apply, h,
    ← smul_add, ← Finset.sum_add_distrib]
  simp only [deriv_add _ _ _ hψ hφ, Pi.add_apply, map_add]

/-- The Dirac operator of a constant complex number `a` times a spinor field is `a` times its
Dirac operator. Here `ℏ` is the reduced Planck constant. The chiral components of the field must
be differentiable. -/
lemma diracOperator_const_smul (a : ℂ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) :
    diracOperator ℏ (a • ψ) = a • diracOperator ℏ ψ := by
  funext x
  have h : (fun y => chiralBasis.equivFun ((a • ψ) y)) =
      a • fun y => chiralBasis.equivFun (ψ y) := by
    funext y
    simp
  rw [Pi.smul_apply, diracOperator_apply, diracOperator_apply, h, smul_comm, Finset.smul_sum]
  simp only [deriv_const_smul _ a hψ, Pi.smul_apply, map_smul, Finset.smul_sum]

/-!

## C. Scalar fields times constant spinors

-/

/-- The Dirac operator on a finite sum of differentiable complex scalar fields `f i` times
constant spinors `u i`. With `ℏ` the reduced Planck constant, each term contributes `i ℏ` times
the sum over the coordinates `μ` of the derivative of `f i` along `μ` times `gamma μ (u i)`. -/
lemma diracOperator_sum_smul {ι : Type} (s : Finset ι) {f : ι → SpaceTime 3 → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (u : ι → Dirac) :
    diracOperator ℏ (fun x => ∑ i ∈ s, f i x • u i) =
      fun x => (Complex.I * ℏ) • ∑ i ∈ s, ∑ μ, ∂_ μ (f i) x • gamma μ (u i) := by
  funext x
  have hcoord : (fun y => chiralBasis.equivFun (∑ i ∈ s, f i y • u i)) =
      ∑ i ∈ s, fun y => f i y • chiralBasis.equivFun (u i) := by
    funext y
    simp only [map_sum, map_smul, Finset.sum_apply]
  rw [diracOperator_apply, hcoord, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_finset_sum μ s fun i hi => (hf i hi).smul_const _]
  rw [Finset.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [deriv_smul_const μ (hf i hi), map_smul, LinearEquiv.symm_apply_apply, map_smul]

/-!

## D. Plane waves and the Dirac equation

-/

variable {ℏ}

/-- The Dirac operator on a finite superposition of plane waves with spinor amplitudes. The plane
wave of the four-momentum `k i` comes with the spinor `u i`. The Dirac operator replaces each
spinor `u i` by `gammaMatrix (k i) (u i)`, the slash of the four-momentum applied to the spinor.
This needs a nonzero reduced Planck constant `ℏ`. -/
lemma diracOperator_sum_planeWave_smul (hℏ : ℏ ≠ 0) {ι : Type} (s : Finset ι)
    (k : ι → Lorentz.Vector) (u : ι → Dirac) :
    diracOperator ℏ (fun x => ∑ i ∈ s, planeWave ℏ (k i) x • u i) =
      fun x => ∑ i ∈ s, planeWave ℏ (k i) x • gammaMatrix (k i) (u i) := by
  rw [diracOperator_sum_smul ℏ s fun i _ => differentiable_planeWave ℏ (k i)]
  funext x
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← I_mul_smul_sum_smul_gamma_apply hℏ]
  simp only [Finset.smul_sum, deriv_planeWave, Pi.smul_apply, smul_eq_mul, smul_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  ring

/-- The Dirac operator on a plane wave of four-momentum `k` times a constant spinor `u` is the
plane wave times `gammaMatrix k u`, the slash of the four-momentum applied to the spinor. This
needs a nonzero reduced Planck constant `ℏ`. -/
lemma diracOperator_planeWave_smul (hℏ : ℏ ≠ 0) (k : Lorentz.Vector) (u : Dirac) :
    diracOperator ℏ (fun x => planeWave ℏ k x • u) =
      fun x => planeWave ℏ k x • gammaMatrix k u := by
  simpa only [Finset.sum_singleton] using
    diracOperator_sum_planeWave_smul hℏ {()} (fun _ => k) (fun _ => u)

variable {c : SpeedOfLight} {m : ℝ}

/-- A plane wave of four-momentum `k` times a constant spinor `u` solves the Dirac equation for
the mass `m` exactly when `u` solves the Dirac equation in momentum space, `k̸ u = m c u`. Here
`c` is the speed of light and the slash `k̸` is `gammaMatrix k`. This needs a nonzero reduced
Planck constant `ℏ`. -/
lemma diracOperator_planeWave_smul_eq_iff (hℏ : ℏ ≠ 0) (k : Lorentz.Vector) (u : Dirac) :
    diracOperator ℏ (fun x => planeWave ℏ k x • u) =
        ((m * c.val : ℝ) : ℂ) • (fun x => planeWave ℏ k x • u) ↔
      u ∈ momentumSpaceSolutions c m k := by
  rw [diracOperator_planeWave_smul hℏ, mem_momentumSpaceSolutions_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hx := congrFun h 0
    simpa only [planeWave_def, map_zero, zero_div, neg_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul, Pi.smul_apply] using hx
  · funext x
    rw [h, Pi.smul_apply, smul_comm]

/-- A finite superposition of plane waves solves the Dirac equation for the mass `m`, if each
spinor amplitude solves the Dirac equation in momentum space at its four-momentum. The plane wave
of the four-momentum `k i` comes with the spinor `u i`, and `u i` is in
`momentumSpaceSolutions c m (k i)`, with `c` the speed of light. This needs a nonzero reduced
Planck constant `ℏ`. -/
lemma diracOperator_sum_planeWave_smul_eq_smul (hℏ : ℏ ≠ 0) {ι : Type} (s : Finset ι)
    (k : ι → Lorentz.Vector) {u : ι → Dirac}
    (hu : ∀ i ∈ s, u i ∈ momentumSpaceSolutions c m (k i)) :
    diracOperator ℏ (fun x => ∑ i ∈ s, planeWave ℏ (k i) x • u i) =
      ((m * c.val : ℝ) : ℂ) • fun x => ∑ i ∈ s, planeWave ℏ (k i) x • u i := by
  rw [diracOperator_sum_planeWave_smul hℏ]
  funext x
  rw [Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(mem_momentumSpaceSolutions_iff.mp (hu i hi)), smul_comm]

/-- A plane wave of the reversed four-momentum `-k` times a constant spinor `u` solves the Dirac
equation for the mass `m` exactly when `u` solves the momentum-space Dirac equation at `k` with
the mass parameter `-m`. -/
lemma diracOperator_planeWave_neg_smul_eq_iff (hℏ : ℏ ≠ 0) (k : Lorentz.Vector) (u : Dirac) :
    diracOperator ℏ (fun x => planeWave ℏ (-k) x • u) =
        ((m * c.val : ℝ) : ℂ) • (fun x => planeWave ℏ (-k) x • u) ↔
      u ∈ momentumSpaceSolutions c (-m) k := by
  rw [diracOperator_planeWave_smul_eq_iff hℏ, momentumSpaceSolutions_neg]

/-- A finite superposition of plane waves of the reversed four-momenta `-k i` solves the Dirac
equation for the mass `m` if each spinor amplitude solves the momentum-space Dirac equation at the
original four-momentum `k i` with the mass parameter `-m`. -/
lemma diracOperator_sum_planeWave_neg_smul_eq_smul (hℏ : ℏ ≠ 0) {ι : Type} (s : Finset ι)
    (k : ι → Lorentz.Vector) {u : ι → Dirac}
    (hu : ∀ i ∈ s, u i ∈ momentumSpaceSolutions c (-m) (k i)) :
    diracOperator ℏ (fun x => ∑ i ∈ s, planeWave ℏ (-k i) x • u i) =
      ((m * c.val : ℝ) : ℂ) • fun x => ∑ i ∈ s, planeWave ℏ (-k i) x • u i :=
  diracOperator_sum_planeWave_smul_eq_smul hℏ s (fun i => -k i)
    fun i hi => (momentumSpaceSolutions_neg c m (k i)).symm ▸ hu i hi

/-!

## E. Lorentz covariance

-/

/-- Lorentz covariance of the Dirac operator. Take an `SL(2, ℂ)` matrix `A` with Lorentz
transformation `Λ`, which is `toLorentzGroup A`. The transformed spinor field takes the value
`rep A (ψ (Λ⁻¹ • x))` at the event `x`. Its Dirac operator, with `ℏ` the reduced Planck constant,
is the transform of the Dirac operator of the original field `ψ`. The chiral components of `ψ`
must be differentiable. -/
lemma diracOperator_rep_apply (ℏ : ℝ) (A : SL(2, ℂ)) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ (fun y => rep A (ψ ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • y))) x =
      rep A (diracOperator ℏ ψ ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • x)) := by
  set Λ := Lorentz.SL2C.toLorentzGroup A with hΛ
  let R : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    ((repCoordCLE A : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ))).restrictScalars ℝ
  have hcoord : (fun y => chiralBasis.equivFun (rep A (ψ (Λ⁻¹ • y)))) =
      R ∘ fun y => chiralBasis.equivFun (ψ (Λ⁻¹ • y)) := by
    funext y
    simp [R, repCoordCLE_apply]
  have hdiff : Differentiable ℝ fun y => chiralBasis.equivFun (ψ (Λ⁻¹ • y)) :=
    hψ.comp (Lorentz.Vector.actionCLM Λ⁻¹).differentiable
  rw [diracOperator_apply, diracOperator_apply, hcoord]
  simp only [deriv_clm_comp _ R hdiff, Function.comp_apply,
    deriv_comp_lorentz_action _ (fun y => chiralBasis.equivFun (ψ y)) hψ Λ⁻¹ x]
  have hR (w : Fin 4 → ℂ) :
      chiralBasis.equivFun.symm (R w) = rep A (chiralBasis.equivFun.symm w) := by
    rw [rep_chiralBasis_equivFun_symm]
    rfl
  have hγ (ν : Fin 1 ⊕ Fin 3) (v : Dirac) :
      rep A (gamma ν v) = ∑ μ, ((Λ⁻¹.1 ν μ : ℝ) : ℂ) • gamma μ (rep A v) := by
    rw [← mul_apply_eq_comp, rep_mul_gamma, ← hΛ, mul_apply_eq_comp, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, Complex.coe_smul]
  rw [map_smul, map_sum]
  simp only [hR, hγ, ← Complex.coe_smul, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- A Lorentz transform of a solution of the Dirac equation is again a solution. Take an
`SL(2, ℂ)` matrix `A` with Lorentz transformation `Λ`, which is `toLorentzGroup A`. If the spinor
field `ψ` solves the Dirac equation for the mass `m`, so does the field with value
`rep A (ψ (Λ⁻¹ • x))` at the event `x`. Here `c` is the speed of light, and the chiral components
of `ψ` must be differentiable. -/
lemma diracOperator_rep_apply_eq_smul (ℏ : ℝ) (A : SL(2, ℂ)) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y)))
    (h : diracOperator ℏ ψ = ((m * c.val : ℝ) : ℂ) • ψ) :
    diracOperator ℏ (fun y => rep A (ψ ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • y))) =
      ((m * c.val : ℝ) : ℂ) • fun y => rep A (ψ ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • y)) := by
  funext x
  rw [diracOperator_rep_apply ℏ A hψ, h, Pi.smul_apply, Pi.smul_apply, map_smul]

/-!

## F. The Klein–Gordon equation for Dirac fields

-/

/-- The square of the Dirac operator. Its value at the event `x` is `-ℏ ^ 2` times the
d'Alembertian of the field, taken in the chiral components. Here `ℏ` is the reduced Planck
constant. This is the identity `(i ℏ γ^μ ∂_μ)² = -ℏ² ∂^μ ∂_μ`. Peskin and Schroeder, section
3.2, use it to derive the Klein–Gordon equation from the Dirac equation. It follows from the
anticommutation relations of the gamma matrices, `sum_sum_gamma_mul_gamma_apply`, and from the
symmetry of second derivatives. The chiral components of the field must be twice continuously
differentiable. -/
lemma diracOperator_diracOperator_apply (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : ContDiff ℝ 2 (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ (diracOperator ℏ ψ) x =
      (-(ℏ ^ 2 : ℂ)) • chiralBasis.equivFun.symm
        (dAlembertian (fun y => chiralBasis.equivFun (ψ y)) x) := by
  set f := fun y => chiralBasis.equivFun (ψ y) with hf
  let G : Fin 1 ⊕ Fin 3 → (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) := fun μ =>
    ((Complex.I * ℏ) • gammaCoordCLM μ).restrictScalars ℝ
  have hG (μ : Fin 1 ⊕ Fin 3) (w : Fin 4 → ℂ) :
      chiralBasis.equivFun.symm (G μ w) =
        (Complex.I * ℏ) • gamma μ (chiralBasis.equivFun.symm w) := by
    rw [gamma_chiralBasis_equivFun_symm, ← map_smul]
    rfl
  have hcoord : (fun y => chiralBasis.equivFun (diracOperator ℏ ψ y)) =
      ∑ μ, G μ ∘ ∂_ μ f := by
    funext y
    apply chiralBasis.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, diracOperator_apply, Finset.sum_apply, map_sum,
      Finset.smul_sum]
    simp only [Function.comp_apply, hG, hf]
  have hderiv (ν : Fin 1 ⊕ Fin 3) :
      ∂_ ν (fun y => chiralBasis.equivFun (diracOperator ℏ ψ y)) x =
        ∑ μ, G μ (∂_ ν (∂_ μ f) x) := by
    rw [hcoord, deriv_finset_sum ν Finset.univ fun μ _ =>
      (G μ).differentiable.comp (differentiable_deriv μ f hψ)]
    simp only [deriv_clm_comp ν (G _) (differentiable_deriv _ f hψ), Finset.sum_apply,
      Function.comp_apply]
  rw [diracOperator_apply]
  simp only [hderiv, map_sum, hG, map_smul, Finset.smul_sum, smul_smul]
  have hsum := sum_sum_gamma_mul_gamma_apply (v := fun ν μ =>
    chiralBasis.equivFun.symm (∂_ ν (∂_ μ f) x)) fun μ ν => by
      rw [deriv_commute μ ν f hψ]
  simp only [mul_apply_eq_comp] at hsum
  simp only [← Finset.smul_sum]
  rw [hsum, dAlembertian_apply, map_sum]
  simp only [← Complex.coe_smul, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  linear_combination (ℏ ^ 2 * (minkowskiMatrix μ μ : ℂ)) * Complex.I_sq

/-- Every solution of the Dirac equation solves the Klein–Gordon equation in each chiral
component. Take a spinor field whose Dirac operator is `m * c.val` times the field, with `m` the
mass and `c` the speed of light. Then the d'Alembertian of its chiral components is
`-((m * c.val) ^ 2 / ℏ ^ 2)` times the components, with `ℏ` the reduced Planck constant. This is
the Klein–Gordon equation for the same mass. The chiral components of the field must be twice
continuously differentiable, and `ℏ` must be nonzero. -/
lemma dAlembertian_eq_of_diracOperator_eq_smul (hℏ : ℏ ≠ 0) {ψ : SpaceTime 3 → Dirac}
    (hψ : ContDiff ℝ 2 (fun y => chiralBasis.equivFun (ψ y)))
    (h : diracOperator ℏ ψ = ((m * c.val : ℝ) : ℂ) • ψ) :
    dAlembertian (fun y => chiralBasis.equivFun (ψ y)) =
      (-((m * c.val) ^ 2 / ℏ ^ 2)) • fun y => chiralBasis.equivFun (ψ y) := by
  funext x
  have h2 := diracOperator_diracOperator_apply ℏ hψ x
  rw [h, diracOperator_const_smul ℏ _ (hψ.differentiable (by norm_num)), h] at h2
  have hℏ2 : (-(ℏ ^ 2 : ℂ)) ≠ 0 := by simpa using hℏ
  apply chiralBasis.equivFun.symm.injective
  apply smul_right_injective Dirac hℏ2
  simp only [← h2, Pi.smul_apply, ← Complex.coe_smul, map_smul, LinearEquiv.symm_apply_apply,
    smul_smul]
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  congr 1
  push_cast
  field_simp

/-!

## G. Charge conjugation of Dirac fields

-/

/-- The Dirac operator commutes with charge conjugation of spinor fields. -/
lemma diracOperator_chargeConjugation (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ (fun y => chargeConjugation (ψ y)) x =
      chargeConjugation (diracOperator ℏ ψ x) := by
  let R : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) := chargeConjugationInChiralCoordinates
  have hcoord : (fun y => chiralBasis.equivFun (chargeConjugation (ψ y))) =
      R ∘ fun y => chiralBasis.equivFun (ψ y) := by
    funext y
    simp only [R, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      chargeConjugationInChiralCoordinates_apply, LinearEquiv.symm_apply_apply]
  rw [diracOperator_apply, diracOperator_apply, hcoord, map_smulₛₗ, map_sum]
  simp only [deriv_clm_comp _ R hψ, Function.comp_apply]
  simp only [R, ContinuousLinearEquiv.coe_coe, ← chargeConjugation_chiralBasis_equivFun_symm,
    chargeConjugation_gamma_apply, Finset.sum_neg_distrib, smul_neg, ← neg_smul]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

/-- The charge conjugate of a solution of the Dirac equation for the mass `m` is again a solution
for the same mass. -/
lemma diracOperator_chargeConjugation_eq_smul (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y)))
    (h : diracOperator ℏ ψ = ((m * c.val : ℝ) : ℂ) • ψ) :
    diracOperator ℏ (fun y => chargeConjugation (ψ y)) =
      ((m * c.val : ℝ) : ℂ) • fun y => chargeConjugation (ψ y) := by
  funext x
  rw [diracOperator_chargeConjugation ℏ hψ, h, Pi.smul_apply, Pi.smul_apply, map_smulₛₗ,
    Complex.conj_ofReal]

/-!

## H. Parity and time reversal of Dirac fields

-/

/-- The Dirac operator commutes with parity of spinor fields. -/
lemma diracOperator_gamma_inl_zero_parity_smul (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ
        (fun y => gamma (Sum.inl 0) (ψ ((LorentzGroup.parity : LorentzGroup 3) • y))) x =
      gamma (Sum.inl 0) (diracOperator ℏ ψ ((LorentzGroup.parity : LorentzGroup 3) • x)) := by
  set P := (LorentzGroup.parity : LorentzGroup 3)
  let R : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) := (gammaCoordCLM (Sum.inl 0)).restrictScalars ℝ
  have hcoord : (fun y => chiralBasis.equivFun (gamma (Sum.inl 0) (ψ (P • y)))) =
      R ∘ fun y => chiralBasis.equivFun (ψ (P • y)) := by
    funext y
    simp [R, gammaCoordCLM_apply]
  have hdiff : Differentiable ℝ fun y => chiralBasis.equivFun (ψ (P • y)) :=
    hψ.comp (Lorentz.Vector.actionCLM P).differentiable
  have hP (μ : Fin 1 ⊕ Fin 3) (w : Fin 1 ⊕ Fin 3 → Fin 4 → ℂ) :
      ∑ ν, P.1 ν μ • w ν = ((minkowskiMatrix μ μ : ℝ) : ℂ) • w μ := by
    refine (Fintype.sum_eq_single μ fun ν h => ?_).trans ?_
    · rw [LorentzGroup.val_parity, minkowskiMatrix.off_diag_zero h, zero_smul]
    · rw [LorentzGroup.val_parity, Complex.coe_smul]
  rw [diracOperator_apply, diracOperator_apply, hcoord]
  simp only [deriv_clm_comp _ R hdiff, Function.comp_apply,
    deriv_comp_lorentz_action _ (fun y => chiralBasis.equivFun (ψ y)) hψ P x, hP]
  simp only [R, ContinuousLinearMap.coe_restrictScalars', map_smul,
    ← gamma_chiralBasis_equivFun_symm, gamma_gamma_inl_zero_apply, smul_smul, Finset.smul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Complex.ofReal_mul, minkowskiMatrix.η_apply_mul_η_apply_diag, Complex.ofReal_one,
    mul_one, map_smul]

/-- Parity of a solution of the Dirac equation for the mass `m` is again a solution for the same
mass. -/
lemma diracOperator_gamma_inl_zero_parity_smul_eq_smul (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y)))
    (h : diracOperator ℏ ψ = ((m * c.val : ℝ) : ℂ) • ψ) :
    diracOperator ℏ
        (fun y => gamma (Sum.inl 0) (ψ ((LorentzGroup.parity : LorentzGroup 3) • y))) =
      ((m * c.val : ℝ) : ℂ) •
        fun y => gamma (Sum.inl 0) (ψ ((LorentzGroup.parity : LorentzGroup 3) • y)) := by
  funext x
  rw [diracOperator_gamma_inl_zero_parity_smul ℏ hψ, h, Pi.smul_apply, Pi.smul_apply, map_smul]

/-- The Dirac operator anticommutes with the chirality `gamma5` of spinor fields. -/
lemma diracOperator_gamma5 (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ (fun y => gamma5 (ψ y)) x = -gamma5 (diracOperator ℏ ψ x) := by
  let R : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    (gamma5CoordCLE : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)).restrictScalars ℝ
  have hcoord : (fun y => chiralBasis.equivFun (gamma5 (ψ y))) =
      R ∘ fun y => chiralBasis.equivFun (ψ y) := by
    funext y
    simp [R, gamma5CoordCLE_apply]
  rw [diracOperator_apply, diracOperator_apply, hcoord]
  simp only [deriv_clm_comp _ R hψ, Function.comp_apply]
  simp only [R, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    ← gamma5_chiralBasis_equivFun_symm]
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, gamma5_mul_gamma, LinearMap.neg_apply, neg_neg]

/-- Reversing every spacetime coordinate of a spinor field reverses the sign of its Dirac
operator. -/
lemma diracOperator_comp_neg (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ (fun y => ψ (-y)) x = -diracOperator ℏ ψ (-x) := by
  rw [diracOperator_apply, diracOperator_apply]
  simp only [SpaceTime.deriv_comp_neg _ hψ, map_neg, Finset.sum_neg_distrib, smul_neg]

/-- The Dirac operator commutes with time reversal of spinor fields. -/
lemma diracOperator_timeReversal (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y))) (x : SpaceTime 3) :
    diracOperator ℏ (fun y => timeReversal (ψ (-((LorentzGroup.parity : LorentzGroup 3) • y)))) x =
      timeReversal (diracOperator ℏ ψ (-((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  have hneg : Differentiable ℝ fun z => chiralBasis.equivFun (ψ (-z)) :=
    hψ.comp differentiable_id.neg
  simp only [timeReversal_apply]
  refine (diracOperator_gamma_inl_zero_parity_smul ℏ
    (differentiable_chiralBasis_equivFun_gamma5
      (differentiable_chiralBasis_equivFun_chargeConjugation hneg)) x).trans ?_
  rw [diracOperator_gamma5 ℏ (differentiable_chiralBasis_equivFun_chargeConjugation hneg),
    diracOperator_chargeConjugation ℏ hneg, diracOperator_comp_neg ℏ hψ]
  simp only [map_neg, neg_neg]

/-- Time reversal of a solution of the Dirac equation for the mass `m` is again a solution for the
same mass. -/
lemma diracOperator_timeReversal_eq_smul (ℏ : ℝ) {ψ : SpaceTime 3 → Dirac}
    (hψ : Differentiable ℝ (fun y => chiralBasis.equivFun (ψ y)))
    (h : diracOperator ℏ ψ = ((m * c.val : ℝ) : ℂ) • ψ) :
    diracOperator ℏ (fun y => timeReversal (ψ (-((LorentzGroup.parity : LorentzGroup 3) • y)))) =
      ((m * c.val : ℝ) : ℂ) •
        fun y => timeReversal (ψ (-((LorentzGroup.parity : LorentzGroup 3) • y))) := by
  funext x
  rw [diracOperator_timeReversal ℏ hψ, h, Pi.smul_apply, Pi.smul_apply, map_smulₛₗ,
    Complex.conj_ofReal]

end Dirac

end Fermion
