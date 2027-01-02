/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.DiracOperator
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.HelicityEquiv
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.SpinOneHalfEquiv
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.USpinor
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.VSpinor
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpin
public import PhyslibFrontier.Relativity.Poincare.PlaneWaveIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
/-!

# The plane-wave integral of a spin-1/2 wave function

## i. Overview

A one-particle state of a free spin-1/2 particle is a wave function `ψ` on an orbit of
four-momenta. Its value at the momentum `k` is a spin state in
`Fermion.Dirac.momentumSpaceSolutions c m q`, a solution of the Dirac equation at the reference
momentum `q` for the mass `m` and the speed of light `c`. The standard Lorentz transformation `L k`
carries it to the spinor amplitude `rep (L k) (ψ k)` of the plane wave of `k`. The field
superposes these plane waves with a measure `ν` on the orbit,

`∫ SpaceTime.planeWave ℏ k x • rep (L k) (ψ k) dν(k)` at the event `x`,

with `ℏ` the reduced Planck constant. On the positive-energy mass shell, take the measure
`d³p / (2 p⁰)`, with `p` the spatial momentum and `p⁰` the energy component of the four-momentum.
The field is then the usual expansion of a positive-energy Dirac field with the spinors `u(p)`. It
is the spin-1/2 analogue of `Lorentz.ISL2C.planeWaveIntegral`.

Physlib's Dirac spinors carry no topology. So the integral is taken in the chiral components
`Fermion.Dirac.chiralBasis`, and each component is a spin-zero plane-wave integral. The integral is
zero if the amplitudes are not integrable.

The field depends linearly on the wave function, which is the superposition principle. It
transforms as a Dirac spinor field under Poincaré transformations, for an invariant measure `ν`. It
solves the Dirac equation, and its chiral components solve the Klein–Gordon equation. The
derivatives need the amplitudes to fall off at large momenta. On the massive and massless
positive-energy shells, the field determines the wave function up to a set of measure zero.

The spin states can also be taken in an equivalent spin space, through
`Lorentz.ISL2C.inducedRepresentationCongr`. For a massive particle of spin one-half this space is
`ℂ²`, and the states of the one-particle Hilbert space give Dirac spinor fields. A square-integrable
wave function need not satisfy the integrability conditions of the Dirac equation, so that equation
is not proved for every state. In `ℂ²` the spinor amplitudes are the spinors `u(k)` of
`Fermion.Dirac.uSpinor`, which grow at most linearly with the momentum. Let `‖k‖` be the Euclidean
norm of the four-momentum `k`. A wave function with `‖k‖ ^ n` times its norm integrable for every
natural number `n` gives a field with smooth chiral components. This field solves the Dirac
equation. Such states, for instance those of bounded energy, are dense in the one-particle Hilbert
space. For a wave function `ψ` in any equivalent spin space, the Dirac equation follows by
applying `Fermion.Dirac.diracOperator_planeWaveIntegral` to `fun k => e (ψ k)`, with `e` the
equivalence to the Dirac solutions.

For a massless particle the chirality `γ⁵`, written `gamma5`, acts on the field through the spin
states. A wave function of helicity `-1/2` alone gives a left-handed field, and one of helicity
`1/2` alone gives a right-handed field.

A massless spin state is a pair of helicity amplitudes, through `Fermion.Dirac.helicityEquiv`.
The spinor amplitudes then grow at most like the square root of the energy. So a wave function
of helicity amplitudes with `‖k‖ ^ n` times its norm integrable for every natural number `n`
gives a field with smooth chiral components. This field solves the massless Dirac equation. A
one-particle state is a pair of states of the two helicity Hilbert spaces, on the measure
`d³p / (2 ‖p‖)`. The states whose fields are smooth solutions are dense.

Charge conjugation of the field conjugates every plane wave. So the charge conjugate of the field
is the superposition of the plane waves of the reversed four-momenta `-k`, with charge conjugate
amplitudes. This formula holds for every wave function. Suppose the spinor amplitudes are
integrable. Suppose also that their norm times the Euclidean norm `‖k‖` of the four-momentum is
integrable. Then the charge conjugate field solves the Dirac equation for the same mass. For a
massive particle with spin states in `ℂ²`, the amplitudes are the antiparticle spinors `v(k)`
with the flipped spin states.
For positive reduced Planck constant `ℏ`, these reversed waves have negative frequency.

Parity and time reversal of Dirac fields reverse the spatial momentum of each plane wave. Let the
measure on the orbit be kept by momentum reversal, `Lorentz.Vector.momentumReversal`. Take a
wave function whose spinor amplitudes are the time gamma matrix `γ⁰` applied to those of `ψ` at
the reversed momenta. Its field is parity of the field of `ψ`, that is `γ⁰` applied to the field
of `ψ` at the event reflected in space. Take instead the amplitudes given by the antilinear time
reversal `Fermion.Dirac.timeReversal` of those of `ψ` at the reversed momenta. The field is then
`Fermion.Dirac.timeReversal` applied to the field of `ψ` at the event reflected in time.

## ii. Key results

- `Fermion.Dirac.planeWaveIntegral` : the plane-wave integral of a spin-1/2 wave function.
- `Fermion.Dirac.chiralBasis_equivFun_planeWaveIntegral_apply` : its chiral components are
  spin-zero plane-wave integrals.
- `Fermion.Dirac.planeWaveIntegral_congr_ae` : wave functions that agree almost everywhere give
  the same field.
- `Fermion.Dirac.planeWaveIntegral_add` : the superposition principle.
- `Fermion.Dirac.planeWaveIntegral_inducedRepresentation` : it transforms as a Dirac spinor field.
- `Fermion.Dirac.deriv_planeWaveIntegral` : the derivatives of its chiral components.
- `Fermion.Dirac.diracOperator_planeWaveIntegral` : it solves the Dirac equation.
- `Fermion.Dirac.dAlembertian_planeWaveIntegral` : its chiral components solve the Klein–Gordon
  equation.
- `Fermion.Dirac.contDiff_planeWaveIntegral` : its chiral components are `N` times continuously
  differentiable when `‖k‖ ^ n` times the norm of the amplitudes is integrable for every natural
  number `n ≤ N`. Here `‖k‖` is the Euclidean norm of the four-momentum `k`.
- `Fermion.Dirac.planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation` : wave
  functions in an equivalent spin space, such as `ℂ²`, give Dirac spinor fields.
- `Fermion.Dirac.planeWaveIntegral_inducedUnitaryRepresentationSpin_one` : the states of the
  massive spin one-half Hilbert space give Dirac spinor fields.
- `Fermion.Dirac.diracOperator_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm` :
  a wave function in `ℂ²` with `‖k‖` and `‖k‖ ^ 2` times its norm integrable gives a solution of
  the Dirac equation.
- `Fermion.Dirac.dense_contDiff_and_diracOperator_planeWaveIntegral_spinOneHalfEquiv_symm_eq_smul` :
  the states of the massive spin one-half Hilbert space, with spin states in `ℂ²`, whose fields are
  smooth solutions of the Dirac equation are dense.
- `Fermion.Dirac.gamma5_planeWaveIntegral` : for a massless particle, the chirality of the field
  is that of its spin states.
- `Fermion.Dirac.gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm_eq_neg` :
  a massless wave function of helicity `-1 / 2` gives a left-handed field.
- `Fermion.Dirac.gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm_eq_self` :
  a massless wave function of helicity `1 / 2` gives a right-handed field.
- `Fermion.Dirac.contDiff_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm` : a
  massless wave function of helicity amplitudes with every `‖k‖ ^ n` times its norm integrable
  gives a field with smooth chiral components.
- `Fermion.Dirac.diracOperator_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm` :
  a massless wave function of helicity amplitudes with integrable norm, and `‖k‖` and `‖k‖ ^ 2`
  times its norm integrable, gives a solution of the massless Dirac equation.
- `Fermion.Dirac.dense_contDiff_and_diracOperator_planeWaveIntegral_helicityEquiv_symm_eq_zero` :
  the massless states, pairs of helicity states, whose fields are smooth solutions of the massless
  Dirac equation are dense.
- `Fermion.Dirac.ae_eq_zero_of_planeWaveIntegral_eq_zero` : on the positive-energy mass shell, a
  field that vanishes at time zero comes from a wave function that vanishes almost everywhere,
  when the chiral components of its spinor amplitudes are integrable.
- `Fermion.Dirac.planeWaveIntegral_inj` : on the positive-energy mass shell, the field determines
  the wave function, when the chiral components of the spinor amplitudes are integrable.
- `Fermion.Dirac.planeWaveIntegral_masslessOrbitMeasure_inj` : the same on the positive-energy
  massless shell.
- `Fermion.Dirac.chargeConjugation_planeWaveIntegral` : the charge conjugate field is the
  superposition of the plane waves of the reversed four-momenta, with charge conjugate amplitudes.
- `Fermion.Dirac.diracOperator_chargeConjugation_planeWaveIntegral` : the charge conjugate field
  solves the Dirac equation for the same mass if the spinor amplitudes are integrable and so is
  their norm times the Euclidean norm `‖k‖` of the four-momentum.
- `chargeConjugation_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm` : for a
  massive wave function in `ℂ²`, the conjugate integral uses reversed four-momenta and
  antiparticle spinors with flipped spin states. The name is in `Fermion.Dirac`.
- `Fermion.Dirac.planeWaveIntegral_eq_gamma_inl_zero_planeWaveIntegral_parity_smul` : reversing
  the momenta of the wave function and applying the time gamma matrix to the spinor amplitudes
  gives parity of the field.
- `Fermion.Dirac.planeWaveIntegral_eq_timeReversal_planeWaveIntegral` : reversing the momenta of
  the wave function and applying time reversal to the spinor amplitudes gives time reversal of the
  field.

## iii. Table of contents

- A. The plane-wave integral
- B. Poincaré covariance
- C. Derivatives, the Dirac and Klein–Gordon equations
- D. Wave functions in an equivalent spin space
- E. Massless fields: chirality and helicity
- F. The field determines the wave function
- G. Charge conjugation and the antiparticle field
- H. Parity and time reversal

## iv. References

* Wikipedia, Dirac equation, section Plane wave solutions, for the plane-wave solutions, their
  superpositions, and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>.
  [ref: wikipedia_dirac_equation]
* Steane, An introduction to spinors, section VI.A, for reading the Dirac equation in momentum
  space as an equation for plane waves. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>.
  [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.5, for the expansion
  of the Dirac field as an integral of plane waves over the spatial momentum `p`, with the spinors
  `u(p)`. [ref: peskin_schroeder_qft]
* Wikipedia, Weyl equation, subsection Helicity, for the left-handed massless spinor having
  helicity `-1 / 2` and the right-handed one `1 / 2`.
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for charge
  conjugation of the Dirac field, which exchanges the particle and antiparticle parts of its
  plane-wave expansion. [ref: peskin_schroeder_qft]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, for parity and time
  reversal of the Dirac field through its plane-wave expansion, which reverse the momenta of the
  modes. [ref: peskin_schroeder_qft]
* Wikipedia contributors, C-symmetry, section Charge conjugation for Dirac fields, for the
  charge conjugate of a solution of the Dirac equation solving it again in the absence of a
  field. <https://en.wikipedia.org/wiki/C-symmetry#Charge_conjugation_for_Dirac_fields>.
  [ref: wikipedia_c_symmetry]

-/

@[expose] public noncomputable section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.SL2C LorentzGroup MeasureTheory
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ} {q : Lorentz.Vector}

/-!

## A. The plane-wave integral

-/

/-- The field of the spin-1/2 wave function `ψ` at the event `x`, the superposition
`∫ SpaceTime.planeWave ℏ k x • rep (L k) (ψ k) dν(k)` of plane waves over the momenta `k`.

Here `ℏ` is the reduced Planck constant, `ν` is a measure on the orbit of the reference momentum
`q`, and `L k` is the standard Lorentz transformation from `q` to `k`. The integral is taken in the
chiral components `chiralBasis.equivFun`, and is zero if these are not integrable. -/
def planeWaveIntegral (ℏ : ℝ) (L : Lorentz.ISL2C.StandardLorentzTransformation q)
    (ν : Measure (MulAction.orbit (restricted 3) q))
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    Dirac :=
  chiralBasis.equivFun.symm
    (∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν)

variable (ℏ : ℝ) (L : Lorentz.ISL2C.StandardLorentzTransformation q)
  (ν : Measure (MulAction.orbit (restricted 3) q))

/-- The defining formula of the plane-wave integral of a spin-1/2 wave function. -/
lemma planeWaveIntegral_def (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν ψ x = chiralBasis.equivFun.symm
      (∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν) := rfl

/-- The chiral components of the field are the integral over the momenta of the plane waves times
the chiral components of the spinor amplitudes. -/
lemma chiralBasis_equivFun_planeWaveIntegral
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ x) =
      ∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν := by
  rw [planeWaveIntegral_def, LinearEquiv.apply_symm_apply]

/-- Integrable spinor amplitudes stay integrable when multiplied by the plane waves at an event,
since a plane wave is a pure phase. -/
lemma integrable_planeWave_smul
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν) (x : SpaceTime 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) q =>
      SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k))) ν :=
  hψ.norm.mono' (((SpaceTime.continuous_planeWave_momentum ℏ x).comp
      continuous_subtypeVal).aestronglyMeasurable.smul hψ.aestronglyMeasurable)
    (ae_of_all _ fun k => by rw [norm_smul, SpaceTime.norm_planeWave, one_mul])

/-- Each chiral component of the field is the spin-zero plane-wave integral of that component of the
spinor amplitudes, when these are integrable. -/
lemma chiralBasis_equivFun_planeWaveIntegral_apply
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν) (x : SpaceTime 3)
    (i : Fin 4) :
    chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ x) i = Lorentz.ISL2C.planeWaveIntegral ℏ ν
      (fun k => chiralBasis.equivFun (rep (L k) (ψ k)) i) x := by
  rw [chiralBasis_equivFun_planeWaveIntegral,
    eval_integral (integrable_planeWave_smul ℏ L ν hψ x).eval, Lorentz.ISL2C.planeWaveIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp [mul_comm]

/-- As functions on spacetime, the chiral components of the field are spin-zero plane-wave
integrals, when the spinor amplitudes are integrable. -/
lemma chiralBasis_equivFun_comp_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν) :
    (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ y)) =
      fun y i => Lorentz.ISL2C.planeWaveIntegral ℏ ν
        (fun k : MulAction.orbit (restricted 3) q => chiralBasis.equivFun (rep (L k) (ψ k)) i) y :=
  funext fun y => funext fun i => chiralBasis_equivFun_planeWaveIntegral_apply ℏ L ν hψ y i

/-- Wave functions that agree almost everywhere give the same field. -/
lemma planeWaveIntegral_congr_ae
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q} (h : ψ =ᵐ[ν] φ) :
    planeWaveIntegral ℏ L ν ψ = planeWaveIntegral ℏ L ν φ :=
  funext fun _ => congrArg chiralBasis.equivFun.symm
    (integral_congr_ae (h.mono fun k hk => by simp only [hk]))

/-- The field of the sum of two wave functions is the sum of their fields, when both have
integrable spinor amplitudes (the superposition principle). -/
lemma planeWaveIntegral_add
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) ν) :
    planeWaveIntegral ℏ L ν (ψ + φ) = planeWaveIntegral ℏ L ν ψ + planeWaveIntegral ℏ L ν φ := by
  funext x
  simp only [planeWaveIntegral_def, Pi.add_apply, Submodule.coe_add, map_add, smul_add]
  rw [integral_add (integrable_planeWave_smul ℏ L ν hψ x) (integrable_planeWave_smul ℏ L ν hφ x),
    map_add]

/-- Multiplying the wave function by a complex number multiplies its field by the same number. -/
lemma planeWaveIntegral_smul (a : ℂ)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) :
    planeWaveIntegral ℏ L ν (a • ψ) = a • planeWaveIntegral ℏ L ν ψ := by
  funext x
  simp only [planeWaveIntegral_def, Pi.smul_apply, Submodule.coe_smul, map_smul,
    smul_comm _ a, integral_smul]

/-- The field of a difference of two wave functions is the difference of their fields, when both
have integrable spinor amplitudes. -/
lemma planeWaveIntegral_sub
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) ν) :
    planeWaveIntegral ℏ L ν (ψ - φ) = planeWaveIntegral ℏ L ν ψ - planeWaveIntegral ℏ L ν φ := by
  funext x
  simp only [planeWaveIntegral_def, Pi.sub_apply, Submodule.coe_sub, map_sub, smul_sub]
  rw [integral_sub (integrable_planeWave_smul ℏ L ν hψ x) (integrable_planeWave_smul ℏ L ν hφ x),
    map_sub]

/-!

## B. Poincaré covariance

-/

/-- The field transforms as a Dirac spinor field under the Poincaré transformation `g`, for a
Lorentz-invariant measure `ν`.

The field of the transformed wave function at the event `x` is `rep g.lorentz` applied to the old
field at the event `g⁻¹ • x`. -/
lemma planeWaveIntegral_inducedRepresentation
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) ν] (g : Lorentz.ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentation ℏ L (littleGroupRep c m q) g ψ) x =
      rep g.lorentz (planeWaveIntegral ℏ L ν ψ (g⁻¹ • x)) := by
  rw [planeWaveIntegral_def, planeWaveIntegral_def, rep_chiralBasis_equivFun_symm,
    ← (repCoordCLE g.lorentz).integral_comp_comm,
    ← integral_smul_eq_self (μ := ν) _ (g := toRestrictedLorentzGroup g.lorentz)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hk : toRestrictedLorentzGroup g⁻¹.lorentz • (toRestrictedLorentzGroup g.lorentz • k) =
      k := by
    rw [Lorentz.ISL2C.lorentz_inv, map_inv, inv_smul_smul]
  have hk' : toRestrictedLorentzGroup g⁻¹.lorentz •
      ((toRestrictedLorentzGroup g.lorentz • k : MulAction.orbit (restricted 3) q) :
        Lorentz.Vector) = k := congrArg Subtype.val hk
  have he : ((toRestrictedLorentzGroup g.lorentz • k : MulAction.orbit (restricted 3) q) :
      Lorentz.Vector) = Lorentz.ISL2C.momentumAction.smul g k := by
    rw [MulAction.orbit.coe_smul, Lorentz.ISL2C.momentumAction_smul]
  have hW : L (Lorentz.ISL2C.momentumAction.smul g k) * Lorentz.ISL2C.wignerElement L g k =
      g.lorentz * L k := by
    rw [Lorentz.ISL2C.lorentz_eq_mul_wignerElement L g k, inv_mul_cancel_right]
  simp only [Lorentz.ISL2C.inducedRepresentation_apply, Submodule.coe_smul,
    coe_littleGroupRep_apply, hk, hk']
  simp only [map_smul, repCoordCLE_apply, LinearEquiv.symm_apply_apply, smul_smul]
  rw [he, ← mul_apply_eq_comp, ← map_mul, hW, map_mul, mul_apply_eq_comp, mul_comm,
    Lorentz.ISL2C.coe_translationPhase_mul_planeWave]

/-!

## C. Derivatives, the Dirac and Klein–Gordon equations

-/

/-- Multiplying the wave function by `-I/ℏ` times `minkowskiMatrix μ μ * k μ` keeps the spinor
amplitudes integrable, when `‖k‖` times their norm is integrable.

Here `I` is the imaginary unit, `ℏ` the reduced Planck constant, `k` the four-momentum on the orbit
and `‖k‖` its Euclidean norm. The product `minkowskiMatrix μ μ * k μ` is the covariant component of
`k` along the coordinate `μ`. -/
lemma integrable_chiralBasis_equivFun_rep_smul (μ : Fin 1 ⊕ Fin 3)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ * ‖chiralBasis.equivFun (rep (L k) (ψ k))‖) ν) :
    Integrable (fun k : MulAction.orbit (restricted 3) q => chiralBasis.equivFun (rep (L k)
      ((-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector) μ : ℝ)) • ψ k))) ν := by
  refine Integrable.of_eval fun i => ?_
  simpa [map_smul] using Lorentz.ISL2C.integrable_neg_I_div_mul_mul ℏ ν μ (hψ.eval i)
    (hψ'.mul_norm_apply_of_mul_norm hψ.aestronglyMeasurable
      (Lorentz.Vector.aestronglyMeasurable_norm_orbit ν) (fun _ => norm_nonneg _) i)

/-- The derivative along the coordinate `μ` of the chiral components of the field is again a field
of this kind. Its wave function is the old one multiplied by `-I/ℏ` times the covariant momentum
component `minkowskiMatrix μ μ * k μ`.

Here `I` is the imaginary unit, `ℏ` the reduced Planck constant, `k` the four-momentum on the orbit
and `‖k‖` its Euclidean norm. The spinor amplitudes and `‖k‖` times their norm must be
integrable. -/
lemma deriv_planeWaveIntegral (μ : Fin 1 ⊕ Fin 3)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ * ‖chiralBasis.equivFun (rep (L k) (ψ k))‖) ν) :
    SpaceTime.deriv μ (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ y)) =
      fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν
        (fun k : MulAction.orbit (restricted 3) q =>
          (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector) μ : ℝ)) • ψ k) y) := by
  have hi' := hψ'.mul_norm_apply_of_mul_norm hψ.aestronglyMeasurable
    (Lorentz.Vector.aestronglyMeasurable_norm_orbit ν) (fun _ => norm_nonneg _)
  funext y
  refine funext fun i => ?_
  rw [chiralBasis_equivFun_comp_planeWaveIntegral ℏ L ν hψ,
    chiralBasis_equivFun_planeWaveIntegral_apply ℏ L ν
    (ψ := fun k : MulAction.orbit (restricted 3) q =>
      (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector) μ : ℝ)) • ψ k)
    (integrable_chiralBasis_equivFun_rep_smul ℏ L ν μ hψ hψ') y i,
    SpaceTime.deriv_pi μ fun i =>
      Lorentz.ISL2C.differentiable_planeWaveIntegral ℏ ν (hψ.eval i) (hi' i)]
  beta_reduce
  rw [Lorentz.ISL2C.deriv_planeWaveIntegral ℏ ν μ (hψ.eval i) (hi' i)]
  simp [map_smul]

variable {ℏ}

/-- The field solves the Dirac equation with mass `m`, when the spinor amplitudes and `‖k‖` times
their norm are integrable.

Here `c` is the speed of light, `ℏ` the nonzero reduced Planck constant, `k` the four-momentum on
the orbit and `‖k‖` its Euclidean norm. -/
lemma diracOperator_planeWaveIntegral (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ * ‖chiralBasis.equivFun (rep (L k) (ψ k))‖) ν) :
    diracOperator ℏ (planeWaveIntegral ℏ L ν ψ) =
      ((m * c.val : ℝ) : ℂ) • planeWaveIntegral ℏ L ν ψ := by
  funext x
  have hint (μ : Fin 1 ⊕ Fin 3) := integrable_planeWave_smul ℏ L ν
    (ψ := fun k : MulAction.orbit (restricted 3) q =>
      (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector) μ : ℝ)) • ψ k)
    (integrable_chiralBasis_equivFun_rep_smul ℏ L ν μ hψ hψ') x
  rw [diracOperator_apply]
  simp only [deriv_planeWaveIntegral ℏ L ν _ hψ hψ', LinearEquiv.symm_apply_apply]
  simp only [planeWaveIntegral_def, gamma_chiralBasis_equivFun_symm,
    ← (gammaCoordCLM _).integral_comp_comm (hint _), Pi.smul_apply]
  rw [← map_sum, ← map_smul, ← map_smul,
    ← integral_finsetSum _ fun μ _ => (gammaCoordCLM μ).integrable_comp (hint μ),
    ← integral_smul, ← integral_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  apply chiralBasis.equivFun.symm.injective
  simp only [map_smul, map_sum, ← gamma_chiralBasis_equivFun_symm, LinearEquiv.symm_apply_apply,
    Submodule.coe_smul]
  rw [smul_comm _ (SpaceTime.planeWave ℏ k x), ← mem_momentumSpaceSolutions_iff.mp
    (rep_apply_mem_momentumSpaceSolutions_of_smul_eq (L.smul_eq k k.2) (ψ k).2),
    ← I_mul_smul_sum_smul_gamma_apply hℏ]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  ring

variable (ℏ)

/-- The chiral components of the field solve the Klein–Gordon equation with mass term
`⟪q, q⟫ₘ / ℏ²`, when the amplitudes and `‖k‖ ^ 2` times their norm are integrable.

Here `q` is the reference momentum, `ℏ` the reduced Planck constant, `k` the four-momentum on the
orbit and `‖k‖` its Euclidean norm. -/
lemma dAlembertian_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hψ₂ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ ^ 2 * ‖chiralBasis.equivFun (rep (L k) (ψ k))‖) ν) :
    SpaceTime.dAlembertian (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ y)) =
      (-(⟪q, q⟫ₘ / ℏ ^ 2)) • fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ y) := by
  have hm := Lorentz.Vector.aestronglyMeasurable_norm_orbit ν
  have hi₂ := hψ₂.mul_norm_apply_of_mul_norm hψ.aestronglyMeasurable (hm.pow 2)
    (fun _ => pow_nonneg (norm_nonneg _) 2)
  have hi' (i : Fin 4) := (hψ.eval i).mul_norm_of_integrable_sq_mul_norm hm (hi₂ i)
  have hd (i : Fin 4) := Lorentz.ISL2C.differentiable_planeWaveIntegral ℏ ν (hψ.eval i) (hi' i)
  have hdd (μ : Fin 1 ⊕ Fin 3) (i : Fin 4) : Differentiable ℝ (SpaceTime.deriv μ
      (Lorentz.ISL2C.planeWaveIntegral ℏ ν (fun k : MulAction.orbit (restricted 3) q =>
        chiralBasis.equivFun (rep (L k) (ψ k)) i))) := by
    rw [Lorentz.ISL2C.deriv_planeWaveIntegral ℏ ν μ (hψ.eval i) (hi' i)]
    exact Lorentz.ISL2C.differentiable_planeWaveIntegral ℏ ν
      (Lorentz.ISL2C.integrable_neg_I_div_mul_mul ℏ ν μ (hψ.eval i) (hi' i))
      (Lorentz.ISL2C.integrable_norm_mul_norm_neg_I_div_mul_mul ℏ ν μ (hψ.eval i) (hi₂ i))
  rw [chiralBasis_equivFun_comp_planeWaveIntegral ℏ L ν hψ]
  funext y
  refine funext fun i => ?_
  simp only [SpaceTime.dAlembertian_apply, SpaceTime.deriv_pi _ hd, SpaceTime.deriv_pi _ (hdd _),
    Finset.sum_apply, Pi.smul_apply]
  rw [← SpaceTime.dAlembertian_apply, Lorentz.ISL2C.dAlembertian_planeWaveIntegral ℏ ν (hψ.eval i)
    (hi₂ i), Pi.smul_apply]

/-- The chiral components of the field are `N` times continuously differentiable, when the
amplitudes are integrable and `‖k‖ ^ n` times their norm is integrable for every natural number
`n ≤ N`. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean norm. -/
lemma contDiff_planeWaveIntegral {N : ℕ∞}
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hψ' : ∀ n : ℕ, n ≤ N → Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ ^ n * ‖chiralBasis.equivFun (rep (L k) (ψ k))‖) ν) :
    ContDiff ℝ N (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ y)) := by
  rw [chiralBasis_equivFun_comp_planeWaveIntegral ℏ L ν hψ]
  exact contDiff_pi.2 fun i => Lorentz.ISL2C.contDiff_planeWaveIntegral ℏ ν fun n hn =>
    (hψ' n hn).mul_norm_apply_of_mul_norm hψ.aestronglyMeasurable
      ((Lorentz.Vector.aestronglyMeasurable_norm_orbit ν).pow n)
      (fun _ => pow_nonneg (norm_nonneg _) n) i

/-!

## D. Wave functions in an equivalent spin space

-/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V}

/-- Wave functions with spin states in a space equivalent to the Dirac solutions, through `e`, also
give Dirac spinor fields.

For spin one-half the spin space can be `ℂ²`, with `e` the inverse of `spinOneHalfEquiv`. -/
lemma planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) ν]
    (e : D.Equiv (littleGroupRep c m q)) (g : Lorentz.ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → V) (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e
        (Lorentz.ISL2C.inducedRepresentation ℏ L D g ψ)) x =
      rep g.lorentz (planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ) (g⁻¹ • x)) := by
  rw [Lorentz.ISL2C.inducedRepresentationCongr_inducedRepresentation,
    planeWaveIntegral_inducedRepresentation]

/-- The states of a one-particle Hilbert space with a unitary spin representation equivalent to the
Dirac one give Dirac spinor fields.

Here `ν` is a Lorentz-invariant measure on the momentum orbit, and the standard Lorentz
transformation `L k` depends measurably on the momentum `k`. -/
lemma planeWaveIntegral_inducedRepresentationCongr_inducedUnitaryRepresentation
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) H}
    (hL : Measurable fun p => (L p).1)
    (hD : Continuous fun y : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × H => D y.1 y.2)
    (hD' : ∀ A v, ‖D A v‖ = ‖v‖) (e : D.Equiv (littleGroupRep c m q)) (g : Lorentz.ISL2C)
    (f : Lp H 2 ν) (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e
        ⇑(Lorentz.ISL2C.inducedUnitaryRepresentation ℏ L hL D hD hD' ν g f)) x =
      rep g.lorentz (planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ⇑f) (g⁻¹ • x)) := by
  rw [← planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation]
  refine congrFun (planeWaveIntegral_congr_ae ℏ L ν ?_) x
  filter_upwards [Lorentz.ISL2C.coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' ν g f]
    with k hk
  rw [Lorentz.ISL2C.inducedRepresentationCongr_apply,
    Lorentz.ISL2C.inducedRepresentationCongr_apply, hk]

section SpinOneHalf

open Lorentz.Vector (restMomentum massiveOrbitMeasure minkowskiProduct_self_eq_of_mem_massShell
  restMomentum_mem_massShell timeComponent_pos_of_mem_massShell
  causallyFollows_zero_of_mem_massShell massiveOrbitMeasure_setOf_timeComponent_le_lt_top)
open scoped ContDiff

variable (hm : 0 < m)

/-- The Lorentz-invariant measure `d³p / (2 p⁰)` on the positive-energy mass shell of the positive
mass `m`, as used by `Lorentz.ISL2C.inducedUnitaryRepresentationSpin`.

Here `p` is the spatial momentum and `p⁰` the energy component of the four-momentum. -/
local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The states of a massive particle of spin one-half, with spin states in `ℂ²`, give Dirac spinor
fields.

The Hilbert space is that of `Lorentz.ISL2C.inducedUnitaryRepresentationSpin` at spin one-half, and
`m` is the positive mass. -/
lemma planeWaveIntegral_inducedUnitaryRepresentationSpin_one (g : Lorentz.ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) μₘ
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm
          ⇑(Lorentz.ISL2C.inducedUnitaryRepresentationSpin ℏ c hm 1 g f)) x =
      rep g.lorentz (planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) μₘ
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm ⇑f) (g⁻¹ • x)) := by
  rw [← planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation]
  refine congrFun (planeWaveIntegral_congr_ae ℏ _ _ ?_) x
  filter_upwards [Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpin ℏ c hm 1 g f] with k hk
  rw [Lorentz.ISL2C.inducedRepresentationCongr_apply,
    Lorentz.ISL2C.inducedRepresentationCongr_apply, hk, Lorentz.Vector.spinRepresentation_one]

variable {ℏ} {ν : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector))}

/-- Let `ξ` be a wave function of spin states in `ℂ²` on the orbit of the rest momentum. Let
`‖k‖ ^ n` times its norm be integrable for every natural number `n`. Then the chiral components
of its Dirac spinor field are smooth. Here `k` is the four-momentum on the orbit and `‖k‖` its
Euclidean norm. -/
lemma contDiff_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm
    {ξ : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) →
      EuclideanSpace ℂ (Fin 2)}
    (hξ : AEStronglyMeasurable ξ ν)
    (hξ' : ∀ n : ℕ, Integrable
      (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) =>
        ‖(k : Lorentz.Vector)‖ ^ n * ‖ξ k‖) ν) :
    ContDiff ℝ ∞ (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ
      (Lorentz.ISL2C.standardBoost c hm) ν (Lorentz.ISL2C.inducedRepresentationCongr ℏ
        (Lorentz.ISL2C.standardBoost c hm) (spinOneHalfEquiv c hm.ne').symm ξ) y)) := by
  refine contDiff_planeWaveIntegral ℏ _ ν ?_ fun n _ => ?_ <;>
    simp only [rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply]
  · exact (integrable_norm_iff (aestronglyMeasurable_chiralBasis_equivFun_uSpinor hm hξ)).1
      (by simpa using integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor hm hξ 0 (hξ' 1))
  · exact integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor hm hξ n (hξ' (n + 1))

/-- Let `ξ` be a wave function of spin states in `ℂ²` on the orbit of the rest momentum. Let `‖k‖`
and `‖k‖ ^ 2` times its norm be integrable. Then its Dirac spinor field solves the Dirac equation
with the mass `m`. Here `k` is the four-momentum on the orbit, `‖k‖` its Euclidean norm, and `ℏ`
the nonzero reduced Planck constant. -/
lemma diracOperator_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm
    (hℏ : ℏ ≠ 0)
    {ξ : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) →
      EuclideanSpace ℂ (Fin 2)}
    (hξ : AEStronglyMeasurable ξ ν)
    (h₁ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) =>
      ‖(k : Lorentz.Vector)‖ * ‖ξ k‖) ν)
    (h₂ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) =>
      ‖(k : Lorentz.Vector)‖ ^ 2 * ‖ξ k‖) ν) :
    diracOperator ℏ (planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm ξ)) =
      ((m * c.val : ℝ) : ℂ) • planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm ξ) := by
  have h₀ := integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor hm hξ 0 (by simpa using h₁)
  refine diracOperator_planeWaveIntegral _ ν hℏ ?_ ?_ <;>
    simp only [rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply]
  · exact (integrable_norm_iff (aestronglyMeasurable_chiralBasis_equivFun_uSpinor hm hξ)).1
      (by simpa using h₀)
  · simpa using integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor hm hξ 1 h₂

variable (ℏ) in
/-- The states of a massive particle of spin one-half whose Dirac spinor fields have smooth chiral
components and solve the Dirac equation are dense in its one-particle Hilbert space. The spin
states are in `ℂ²`, `m` is the positive mass and `ℏ` the nonzero reduced Planck constant. -/
lemma dense_contDiff_and_diracOperator_planeWaveIntegral_spinOneHalfEquiv_symm_eq_smul
    (hℏ : ℏ ≠ 0) :
    Dense {f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ |
      ContDiff ℝ ∞ (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ
        (Lorentz.ISL2C.standardBoost c hm) μₘ (Lorentz.ISL2C.inducedRepresentationCongr ℏ
          (Lorentz.ISL2C.standardBoost c hm) (spinOneHalfEquiv c hm.ne').symm ⇑f) y)) ∧
      diracOperator ℏ (planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) μₘ
          (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
            (spinOneHalfEquiv c hm.ne').symm ⇑f)) =
        ((m * c.val : ℝ) : ℂ) • planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) μₘ
          (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
            (spinOneHalfEquiv c hm.ne').symm ⇑f)} := by
  refine (Lorentz.Vector.dense_setOf_forall_integrable_pow_mul_norm
    (E := EuclideanSpace ℂ (Fin 2))
    (causallyFollows_zero_of_mem_massShell (restMomentum_mem_massShell hm))
    fun r => (massiveOrbitMeasure_setOf_timeComponent_le_lt_top _ _ r).ne).mono fun f hf => ?_
  exact ⟨contDiff_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm hm
    (Lp.aestronglyMeasurable f) hf,
    diracOperator_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm hm hℏ
      (Lp.aestronglyMeasurable f) (by simpa using hf 1) (hf 2)⟩

end SpinOneHalf

/-!

## E. Massless fields: chirality and helicity

-/

/-- For a massless particle, the chirality `gamma5` of the field is obtained by applying `gamma5` to
every spin state. -/
lemma gamma5_planeWaveIntegral
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c 0 q) (x : SpaceTime 3) :
    gamma5 (planeWaveIntegral ℏ L ν ψ x) = planeWaveIntegral ℏ L ν
      (fun k => ⟨gamma5 (ψ k), gamma5_apply_mem_momentumSpaceSolutions_zero (ψ k).2⟩) x := by
  rw [planeWaveIntegral_def, planeWaveIntegral_def, gamma5_chiralBasis_equivFun_symm,
    ← gamma5CoordCLE.integral_comp_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [map_smul, gamma5CoordCLE_apply, LinearEquiv.symm_apply_apply, ← mul_apply_eq_comp,
    ← rep_mul_gamma5_eq_gamma5_mul_rep, mul_apply_eq_comp]

variable {E : ℝ}

open Lorentz.Vector (masslessMomentum) in
/-- The chirality `gamma5` of a massless field changes the sign of the helicity `-1/2` amplitude and
keeps the helicity `1/2` amplitude.

Here `E` is the nonzero energy of the reference momentum along the z axis. -/
lemma gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm (hE : E ≠ 0)
    (L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2))
    (ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E 2)))
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E 2) → ℂ × ℂ) (x : SpaceTime 3) :
    gamma5 (planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE).symm ψ) x) =
      planeWaveIntegral ℏ L ν (Lorentz.ISL2C.inducedRepresentationCongr ℏ L
        (helicityEquiv c hE).symm fun k => (-(ψ k).1, (ψ k).2)) x := by
  rw [gamma5_planeWaveIntegral]
  refine congrArg (fun φ => planeWaveIntegral ℏ L ν φ x) (funext fun k => Subtype.ext ?_)
  exact gamma5_coe_helicityEquiv_symm_apply hE (ψ k)

open Lorentz.Vector (masslessMomentum) in
/-- A massless wave function of helicity `-1/2` alone gives a left-handed field, with `gamma5` equal
to `-1`. -/
lemma gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm_eq_neg (hE : E ≠ 0)
    (L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2))
    (ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E 2)))
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E 2) → ℂ × ℂ)
    (hψ : ∀ k, (ψ k).2 = 0) (x : SpaceTime 3) :
    gamma5 (planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE).symm ψ) x) =
      -planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE).symm ψ) x := by
  have h : (fun k => (-(ψ k).1, (ψ k).2)) = (-1 : ℂ) • ψ :=
    funext fun k => by rw [Pi.smul_apply, neg_one_smul, Prod.neg_mk, hψ k, neg_zero]
  rw [gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm, h, map_smul,
    planeWaveIntegral_smul, Pi.smul_apply, neg_one_smul]

open Lorentz.Vector (masslessMomentum) in
/-- A massless wave function of helicity `1/2` alone gives a right-handed field, with `gamma5` equal
to `1`. -/
lemma gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm_eq_self (hE : E ≠ 0)
    (L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2))
    (ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E 2)))
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E 2) → ℂ × ℂ)
    (hψ : ∀ k, (ψ k).1 = 0) (x : SpaceTime 3) :
    gamma5 (planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE).symm ψ) x) =
      planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE).symm ψ) x := by
  have h : (fun k => (-(ψ k).1, (ψ k).2)) = ψ :=
    funext fun k => by rw [hψ k, neg_zero, ← hψ k]
  rw [gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm, h]

section MasslessHelicity

open Lorentz.Vector (masslessMomentum masslessOrbitMeasure minkowskiProduct_masslessMomentum_self
  timeComponent_pos_of_mem_massShell masslessMomentum_mem_massShell
  causallyFollows_zero_of_mem_massShell masslessOrbitMeasure_setOf_timeComponent_le_lt_top)
open scoped ContDiff

variable (hE : 0 < E)

/-- The Lorentz-invariant measure `d³p / (2 ‖p‖)` on the positive-energy massless shell, as used by
`Lorentz.ISL2C.inducedUnitaryRepresentationHelicity`. Here `p` is the spatial momentum. -/
local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-- Let `ψ` be a wave function of helicity amplitudes on the massless orbit of positive energy `E`.
Let `‖k‖ ^ n` times its norm be integrable for every natural number `n`. Then the chiral
components of its Dirac spinor field are smooth. Here `k` is the four-momentum on the orbit and
`‖k‖` its Euclidean norm. The standard Lorentz transformation `L k` depends measurably on `k`. -/
lemma contDiff_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm
    {L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2)}
    (hL : Measurable fun p => (L p).1)
    {ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E 2))}
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E 2) → ℂ × ℂ}
    (hψ : AEStronglyMeasurable ψ ν)
    (hψ' : ∀ n : ℕ, Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ ^ n * ‖ψ k‖) ν) :
    ContDiff ℝ ∞ (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν
      (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE.ne').symm ψ) y)) := by
  have h₀ := integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm hE hL hψ 0
    (hψ' 0) (hψ' 1)
  refine contDiff_planeWaveIntegral ℏ L ν ?_ fun n _ => ?_ <;>
    simp only [Lorentz.ISL2C.inducedRepresentationCongr_apply]
  · exact (integrable_norm_iff
      (aestronglyMeasurable_chiralBasis_equivFun_rep_helicityEquiv_symm hE.ne' hL hψ)).1
      (by simpa using h₀)
  · exact integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm hE hL hψ n (hψ' n)
      (hψ' (n + 1))

variable {ℏ} in
/-- Let `ψ` be a wave function of helicity amplitudes on the massless orbit of positive energy `E`.
Let its norm, and `‖k‖` and `‖k‖ ^ 2` times its norm, be integrable. Then its Dirac spinor field
solves the massless Dirac equation. Here `k` is the four-momentum on the orbit and `‖k‖` its
Euclidean norm. `ℏ` is the nonzero reduced Planck constant. The standard Lorentz transformation
`L k` depends measurably on `k`. -/
lemma diracOperator_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm
    (hℏ : ℏ ≠ 0) {L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2)}
    (hL : Measurable fun p => (L p).1)
    {ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E 2))}
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E 2) → ℂ × ℂ}
    (hψ : AEStronglyMeasurable ψ ν)
    (h₀ : Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖ψ k‖) ν)
    (h₁ : Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ * ‖ψ k‖) ν)
    (h₂ : Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ ^ 2 * ‖ψ k‖) ν) :
    diracOperator ℏ (planeWaveIntegral ℏ L ν
      (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE.ne').symm ψ)) = 0 := by
  have hi := integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm hE hL hψ 0
    (by simpa using h₀) (by simpa using h₁)
  rw [diracOperator_planeWaveIntegral _ ν hℏ ?_ ?_, zero_mul, Complex.ofReal_zero, zero_smul] <;>
    simp only [Lorentz.ISL2C.inducedRepresentationCongr_apply]
  · exact (integrable_norm_iff
      (aestronglyMeasurable_chiralBasis_equivFun_rep_helicityEquiv_symm hE.ne' hL hψ)).1
      (by simpa using hi)
  · have h := integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm hE hL hψ 1
      (by simpa using h₁) h₂
    simpa using h

variable {ℏ} in
/-- The states of a massless Dirac particle whose fields have smooth chiral components and solve
the massless Dirac equation are dense. A state is a pair of states of the two helicity Hilbert
spaces, of helicity `-1 / 2` and `1 / 2`. The reference momentum has positive energy `E` along the
z axis. The standard Lorentz transformation `L k` depends measurably on the four-momentum `k`.
`ℏ` is the nonzero reduced Planck constant. -/
lemma dense_contDiff_and_diracOperator_planeWaveIntegral_helicityEquiv_symm_eq_zero
    (hℏ : ℏ ≠ 0) {L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2)}
    (hL : Measurable fun p => (L p).1) :
    Dense {f : Lp ℂ 2 μ₀ × Lp ℂ 2 μ₀ |
      ContDiff ℝ ∞ (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L μ₀
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE.ne').symm
          fun k => (f.1 k, f.2 k)) y)) ∧
      diracOperator ℏ (planeWaveIntegral ℏ L μ₀
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE.ne').symm
          fun k => (f.1 k, f.2 k))) = 0} := by
  have hS := Lorentz.Vector.dense_setOf_forall_integrable_pow_mul_norm (E := ℂ) (ν := μ₀)
    (causallyFollows_zero_of_mem_massShell (masslessMomentum_mem_massShell hE 2))
    fun r => (masslessOrbitMeasure_setOf_timeComponent_le_lt_top _ _ r).ne
  refine (hS.prod hS).mono ?_
  rintro ⟨f₁, f₂⟩ ⟨h₁, h₂⟩
  have hψ : AEStronglyMeasurable (fun k => (f₁ k, f₂ k)) μ₀ :=
    (Lp.aestronglyMeasurable f₁).prodMk (Lp.aestronglyMeasurable f₂)
  have hψ' (n : ℕ) : Integrable (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E 2) =>
      ‖(k : Lorentz.Vector)‖ ^ n * ‖(f₁ k, f₂ k)‖) μ₀ :=
    ((h₁ n).add (h₂ n)).mono' (((Lorentz.Vector.aestronglyMeasurable_norm_orbit _).pow n).mul
      hψ.norm) (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add, Prod.norm_def]
        exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
          (by positivity))
  exact ⟨contDiff_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm ℏ hE hL hψ hψ',
    diracOperator_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm hE hℏ hL hψ
      (by simpa using hψ' 0) (by simpa using hψ' 1) (hψ' 2)⟩

end MasslessHelicity

/-!

## F. The field determines the wave function

-/

variable {ℏ}

/-- A wave function vanishes almost everywhere if the chiral components of its spinor amplitudes
do. -/
private lemma ae_eq_zero_of_forall_ae_chiralBasis_equivFun_eq_zero
    {ν : Measure (MulAction.orbit (restricted 3) q)}
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (h : ∀ i : Fin 4, ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂ν,
      chiralBasis.equivFun (rep (L k) (ψ k)) i = 0) :
    ψ =ᵐ[ν] 0 := by
  filter_upwards [ae_all_iff.2 h] with k hk
  have h0 : rep (L k) (ψ k) = 0 :=
    chiralBasis.equivFun.injective (by rw [map_zero]; exact funext hk)
  rw [Pi.zero_apply, ← Submodule.coe_eq_zero, ← map_eq_zero_iff _ (rep.apply_bijective (L k)).1]
  exact h0

section MassiveOrbit

open Lorentz.Vector (massiveOrbitMeasure)

variable (hq : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

/-- On the positive-energy mass shell, a field that vanishes at time zero comes from a wave function
that vanishes almost everywhere.

The measure is `d³p / (2 p⁰)`, with `p` the spatial momentum and `p⁰` the energy component of the
four-momentum. The spinor amplitudes must be integrable and the reduced Planck constant `ℏ`
nonzero. -/
lemma ae_eq_zero_of_planeWaveIntegral_eq_zero (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (massiveOrbitMeasure hq ht))
    (h : ∀ x : SpaceTime 3, x.timeComponent = 0 →
      planeWaveIntegral ℏ L (massiveOrbitMeasure hq ht) ψ x = 0) :
    ψ =ᵐ[massiveOrbitMeasure hq ht] 0 :=
  ae_eq_zero_of_forall_ae_chiralBasis_equivFun_eq_zero L fun i =>
    Lorentz.ISL2C.ae_eq_zero_of_planeWaveIntegral_eq_zero hq ht hℏ (hψ.eval i) fun x hx => by
      rw [← chiralBasis_equivFun_planeWaveIntegral_apply ℏ L _ hψ x i, h x hx, map_zero,
        Pi.zero_apply]

/-- On the positive-energy mass shell, two wave functions with integrable spinor amplitudes give the
same field exactly when they agree almost everywhere. -/
lemma planeWaveIntegral_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (massiveOrbitMeasure hq ht))
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) (massiveOrbitMeasure hq ht)) :
    planeWaveIntegral ℏ L (massiveOrbitMeasure hq ht) ψ =
      planeWaveIntegral ℏ L (massiveOrbitMeasure hq ht) φ ↔
        ψ =ᵐ[massiveOrbitMeasure hq ht] φ := by
  refine ⟨fun h => (sub_ae_eq_zero _ _).1 ?_, planeWaveIntegral_congr_ae ℏ L _⟩
  refine ae_eq_zero_of_planeWaveIntegral_eq_zero L hq ht hℏ ?_ fun x _ => ?_
  · exact (hψ.sub hφ).congr (ae_of_all _ fun k => by simp)
  · rw [planeWaveIntegral_sub ℏ L _ hψ hφ, h, sub_self, Pi.zero_apply]

end MassiveOrbit

section MasslessOrbit

open Lorentz.Vector (masslessOrbitMeasure)

variable (hq : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

/-- On the positive-energy massless shell, a field that vanishes at time zero comes from a wave
function that vanishes almost everywhere.

The measure is `d³p / (2 ‖p‖)`, with `p` the spatial momentum. The spinor amplitudes must be
integrable and the reduced Planck constant `ℏ` nonzero. -/
lemma ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (masslessOrbitMeasure hq ht))
    (h : ∀ x : SpaceTime 3, x.timeComponent = 0 →
      planeWaveIntegral ℏ L (masslessOrbitMeasure hq ht) ψ x = 0) :
    ψ =ᵐ[masslessOrbitMeasure hq ht] 0 :=
  ae_eq_zero_of_forall_ae_chiralBasis_equivFun_eq_zero L fun i =>
    Lorentz.ISL2C.ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero hq ht hℏ
      (hψ.eval i) fun x hx => by
        rw [← chiralBasis_equivFun_planeWaveIntegral_apply ℏ L _ hψ x i, h x hx, map_zero,
          Pi.zero_apply]

/-- On the positive-energy massless shell, two wave functions with integrable spinor amplitudes give
the same field exactly when they agree almost everywhere. -/
lemma planeWaveIntegral_masslessOrbitMeasure_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (masslessOrbitMeasure hq ht))
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) (masslessOrbitMeasure hq ht)) :
    planeWaveIntegral ℏ L (masslessOrbitMeasure hq ht) ψ =
      planeWaveIntegral ℏ L (masslessOrbitMeasure hq ht) φ ↔
        ψ =ᵐ[masslessOrbitMeasure hq ht] φ := by
  refine ⟨fun h => (sub_ae_eq_zero _ _).1 ?_, planeWaveIntegral_congr_ae ℏ L _⟩
  refine ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero L hq ht hℏ ?_ fun x _ => ?_
  · exact (hψ.sub hφ).congr (ae_of_all _ fun k => by simp)
  · rw [planeWaveIntegral_sub ℏ L _ hψ hφ, h, sub_self, Pi.zero_apply]

end MasslessOrbit

/-!

## G. Charge conjugation and the antiparticle field

-/

/-- The charge conjugate of the field of a spin-1/2 wave function is the superposition of the
plane waves of the reversed four-momenta, with the charge conjugate spinor amplitudes. -/
lemma chargeConjugation_planeWaveIntegral
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    chargeConjugation (planeWaveIntegral ℏ L ν ψ x) = chiralBasis.equivFun.symm
      (∫ k, SpaceTime.planeWave ℏ (-(k : Lorentz.Vector)) x •
        chiralBasis.equivFun (chargeConjugation (rep (L k) (ψ k))) ∂ν) := by
  rw [planeWaveIntegral_def, chargeConjugation_chiralBasis_equivFun_symm,
    ← chargeConjugationInChiralCoordinates.integral_comp_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [chargeConjugationInChiralCoordinates_apply, map_smul,
    LinearEquiv.symm_apply_apply, map_smulₛₗ,
    map_smul, SpaceTime.planeWave_neg]

/-- The charge conjugate of the plane-wave integral of a spin-1/2 wave function of mass `m`
solves the Dirac equation for mass `m` if its spinor amplitudes are integrable and so is their
norm times the Euclidean norm of the four-momentum. -/
lemma diracOperator_chargeConjugation_planeWaveIntegral (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ * ‖chiralBasis.equivFun (rep (L k) (ψ k))‖) ν) :
    diracOperator ℏ (fun y => chargeConjugation (planeWaveIntegral ℏ L ν ψ y)) =
      ((m * c.val : ℝ) : ℂ) • fun y => chargeConjugation (planeWaveIntegral ℏ L ν ψ y) := by
  refine diracOperator_chargeConjugation_eq_smul ℏ ?_
    (diracOperator_planeWaveIntegral L ν hℏ hψ hψ')
  refine (contDiff_planeWaveIntegral ℏ L ν (N := 1) hψ fun n hn => ?_).differentiable one_ne_zero
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by exact_mod_cast hn) with rfl | rfl
  · simpa using hψ.norm
  · simpa using hψ'

open Lorentz.Vector (restMomentum) in
open Matrix in
/-- Charge conjugation of the plane-wave integral of a massive spin one-half wave function in
`ℂ²` gives the integral of waves with reversed four-momenta and antiparticle spinors with
flipped spin states. -/
lemma chargeConjugation_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm
    (hm : 0 < m) {ν : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector))}
    (ξ : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) →
      EuclideanSpace ℂ (Fin 2)) (x : SpaceTime 3) :
    chargeConjugation (planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm ξ) x) =
      chiralBasis.equivFun.symm (∫ k, SpaceTime.planeWave ℏ (-(k : Lorentz.Vector)) x •
        chiralBasis.equivFun (vSpinor c hm k.1
          (WithLp.toLp 2 (-(metricRaw *ᵥ star (ξ k).ofLp)))) ∂ν) := by
  rw [chargeConjugation_planeWaveIntegral]
  simp only [rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply,
    chargeConjugation_uSpinor_apply]

/-!

## H. Parity and time reversal

-/

open Lorentz.Vector (momentumReversal coe_momentumReversal_apply) in
/-- Applying parity to the spinor amplitudes of a wave function at the reversed momenta applies
parity to its Dirac spinor field. -/
lemma planeWaveIntegral_eq_gamma_inl_zero_planeWaveIntegral_parity_smul
    (hν : MeasurePreserving (momentumReversal q) ν ν)
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (h : ∀ k : MulAction.orbit (restricted 3) q, rep (L k) (φ k : Dirac) = gamma (Sum.inl 0)
      (rep (L (momentumReversal q k)) (ψ (momentumReversal q k))))
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν φ x = gamma (Sum.inl 0)
      (planeWaveIntegral ℏ L ν ψ ((LorentzGroup.parity : LorentzGroup 3) • x)) := by
  rw [planeWaveIntegral_def, planeWaveIntegral_def, gamma_inl_zero_chiralBasis_equivFun_symm,
    ← gammaInlZeroCoordCLE.integral_comp_comm]
  congr 1
  refine (integral_congr_ae (ae_of_all _ fun k => ?_)).trans (hν.integral_comp'
    fun k : MulAction.orbit (restricted 3) q => gammaInlZeroCoordCLE (SpaceTime.planeWave ℏ k
      ((LorentzGroup.parity : LorentzGroup 3) • x) • chiralBasis.equivFun (rep (L k) (ψ k))))
  rw [map_smul, gammaInlZeroCoordCLE_apply, LinearEquiv.symm_apply_apply, ← h,
    coe_momentumReversal_apply, SpaceTime.planeWave_lorentzGroup_smul]

open Lorentz.Vector (momentumReversal coe_momentumReversal_apply) in
/-- Applying time reversal to the spinor amplitudes of a wave function at the reversed momenta
applies time reversal to its Dirac spinor field. -/
lemma planeWaveIntegral_eq_timeReversal_planeWaveIntegral
    (hν : MeasurePreserving (momentumReversal q) ν ν)
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (h : ∀ k : MulAction.orbit (restricted 3) q, rep (L k) (φ k : Dirac) =
      timeReversal (rep (L (momentumReversal q k)) (ψ (momentumReversal q k))))
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν φ x =
      timeReversal (planeWaveIntegral ℏ L ν ψ (-((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  rw [timeReversal_apply, chargeConjugation_planeWaveIntegral, gamma5_chiralBasis_equivFun_symm,
    ← gamma5CoordCLE.integral_comp_comm, gamma_inl_zero_chiralBasis_equivFun_symm,
    ← gammaInlZeroCoordCLE.integral_comp_comm, planeWaveIntegral_def]
  congr 1
  refine (integral_congr_ae (ae_of_all _ fun k => ?_)).trans (hν.integral_comp'
    fun k : MulAction.orbit (restricted 3) q => gammaInlZeroCoordCLE (gamma5CoordCLE
      (SpaceTime.planeWave ℏ (-(k : Lorentz.Vector))
        (-((LorentzGroup.parity : LorentzGroup 3) • x)) •
          chiralBasis.equivFun (chargeConjugation (rep (L k) (ψ k))))))
  rw [map_smul, map_smul, gamma5CoordCLE_apply, LinearEquiv.symm_apply_apply,
    gammaInlZeroCoordCLE_apply, LinearEquiv.symm_apply_apply, ← timeReversal_apply, ← h,
    coe_momentumReversal_apply, SpaceTime.planeWave_neg, SpaceTime.planeWave_apply_neg,
    Complex.conj_conj, SpaceTime.planeWave_lorentzGroup_smul]

end Dirac

end Fermion
