/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.MeasureTheory.Group.Integral
public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.L1Space.Integrable
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Fourier.Inversion
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitMeasure
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitMeasure
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.MomentumReversal
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
/-!

# The plane-wave integral of a spin-zero wave function

## i. Overview

A one-particle state of spin zero is a wave function `ψ` on an orbit of four-momenta. To see the
particle in spacetime one superposes plane waves of all the momenta on the orbit, weighted by the
wave function. The superposition is an integral with a Lorentz-invariant measure `ν` on the orbit:

`∫ ψ k * exp(-i ⟪k, x⟫ₘ / ℏ) dν(k)` at the event `x`.

Here `ℏ` is the reduced Planck constant and `exp(-i ⟪k, x⟫ₘ / ℏ)` is `SpaceTime.planeWave ℏ k x`.
On the positive-energy mass shell, with the measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`, this is the usual positive-frequency solution of the
Klein–Gordon equation. With the counting measure on the orbit, the integral of a wave function
that is nonzero at only finitely many momenta is a finite sum of plane waves.

In this module we define the plane-wave integral and prove:

- for an integrable wave function it is linear, and bounded by the integral of `‖ψ k‖`;
- it is a scalar field: after transforming the wave function by a Poincaré transformation `g`
  with the spin-zero induced representation, the field at the event `x` is the old field at the
  event `g⁻¹ • x`. This holds for every wave function, and so for every state of the one-particle
  Hilbert space `Lp ℂ 2 ν`. It needs the invariance of the measure `ν`. The integral is a genuine
  superposition only for integrable wave functions. Otherwise it is zero by convention. The
  invariant measure `d³p / (2 p⁰)` on a mass shell is infinite, so a square-integrable state
  need not be integrable;
- a translation of the wave function by `a` translates the field by `a`, for every measure on the
  orbit and every one-dimensional representation of the little group. The translation only
  multiplies the wave function by phases, which the plane waves absorb;
- its derivatives are again plane-wave integrals. The derivative along the coordinate `μ`
  multiplies the wave function by `-I/ℏ` times the covariant component
  `minkowskiMatrix μ μ * k μ` of the momentum. Here `I` is the imaginary unit;
- it is `N` times continuously differentiable if `‖k‖ ^ n * ‖ψ k‖` is integrable for every
  natural number `n ≤ N`. It is the Fourier transform of the wave function, carried from the
  orbit to all four-momenta. This needs the orbit to be a measurable set of four-momenta
  (`Lorentz.Vector.measurableSet_orbit`);
- it solves the Klein–Gordon equation with the mass term `⟪q, q⟫ₘ / ℏ²`, where `q` is the
  reference momentum of the orbit. On a mass shell `⟪q, q⟫ₘ` is the square of the product of the
  mass and the speed of light;
- on the positive-energy mass shell, with the measure `d³p / (2 p⁰)`, the field determines an
  integrable wave function up to a set of measure zero. Its values at time zero already do. At
  time zero the field is the spatial Fourier transform of the wave function divided by `2 p⁰`, a
  function of the spatial momentum `p`. The Fourier transform of an integrable function
  determines it;
- the same holds on the positive-energy massless shell, with the measure `d³p / (2 ‖p‖)` of
  `Lorentz.Vector.masslessOrbitMeasure`. Here `p` is the spatial momentum;
- on the positive-energy massless shell, the real part of the field also determines the wave
  function, if `‖k‖ * ‖ψ k‖` is integrable too. At time zero the real part only sees the wave
  function at `p` plus the complex conjugate of the wave function at `-p`. Its time derivative
  sees the difference of the two. Real fields, such as the electromagnetic potential, need this;
- the same holds on the positive-energy mass shell, with the measure `d³p / (2 p⁰)`. Real massive
  fields, such as the Proca field, need this;
- the states whose fields are smooth Klein–Gordon solutions are dense. This needs an orbit in the
  causal future of the origin. It also needs a measure that gives finite measure to the
  four-momenta below every energy cut-off. Such states come from cutting a wave function off at a
  bounded time component. The time component is the energy divided by the speed of light. The
  positive-energy mass shell with `d³p / (2 p⁰)` meets both conditions
  (`Lorentz.ISL2C.dense_contDiff_and_dAlembertian_planeWaveIntegral_massiveOrbitMeasure_eq_smul`).
  So does the positive-energy massless shell with `d³p / (2 ‖p‖)`. There the mass term vanishes,
  and the fields solve the wave equation
  (`Lorentz.ISL2C.dense_contDiff_and_dAlembertian_planeWaveIntegral_masslessOrbitMeasure_eq_zero`).

Parity reverses the spatial momentum of a particle, `Lorentz.Vector.momentumReversal`. When the
measure on the orbit is kept by momentum reversal, reversing the momenta of the wave function
reflects its field in space, as for a scalar field. Time reversal also reverses the spatial
momentum, and conjugates the wave function. Reversing the momenta of the wave function and taking
its complex conjugate gives the complex conjugate of the field at the event reflected in time,
`-(LorentzGroup.parity • x)`.

The derivatives need moment conditions on the wave function. We ask that
`‖k‖ * ‖ψ k‖` is integrable for one derivative, and `‖k‖ ^ 2 * ‖ψ k‖` for two. Here `‖k‖` is
Physlib's Euclidean norm of the components of the four-momentum. Then one may differentiate
under the integral sign.

## ii. Key results

- `Lorentz.ISL2C.planeWaveIntegral` : the plane-wave integral of a spin-zero wave function.
- `Lorentz.ISL2C.planeWaveIntegral_count_eq_sum` : with the counting measure, finitely many momenta
  give a finite sum of plane waves.
- `Lorentz.ISL2C.planeWaveIntegral_congr_ae` : wave functions that agree almost everywhere give
  the same field.
- `Lorentz.ISL2C.planeWaveIntegral_inducedRepresentation_trivial` : it transforms as a scalar
  field.
- `Lorentz.ISL2C.planeWaveIntegral_inducedUnitaryRepresentation_trivial` : the same for the
  states of the one-particle Hilbert space.
- `Lorentz.ISL2C.planeWaveIntegral_inducedRepresentation_ofTranslation` : translating the wave
  function translates the field.
- `Lorentz.ISL2C.deriv_planeWaveIntegral` : its derivatives.
- `Lorentz.ISL2C.contDiff_planeWaveIntegral` : it is `N` times continuously differentiable when
  `‖k‖ ^ n * ‖ψ k‖` is integrable for every natural number `n ≤ N`.
- `Lorentz.ISL2C.dAlembertian_planeWaveIntegral` : it solves the Klein–Gordon equation with the
  mass term of the orbit.
- `Lorentz.ISL2C.ae_eq_zero_of_planeWaveIntegral_eq_zero` : on the positive-energy mass shell,
  a field that vanishes at time zero comes from an integrable wave function that vanishes almost
  everywhere.
- `Lorentz.ISL2C.planeWaveIntegral_inj` : on the positive-energy mass shell, the field
  determines an integrable wave function.
- `Lorentz.ISL2C.planeWaveIntegral_masslessOrbitMeasure_inj` : the same on the positive-energy
  massless shell.
- `Lorentz.ISL2C.ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero` :
  on the positive-energy massless shell, a real field that vanishes at time zero relates the wave
  function at opposite spatial momenta.
- `Lorentz.ISL2C.ae_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero` : on the
  positive-energy massless shell, a real field that vanishes everywhere comes from a wave
  function that vanishes almost everywhere.
- `Lorentz.ISL2C.ae_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero` : the same on the
  positive-energy mass shell.
- `Lorentz.ISL2C.dAlembertian_planeWaveIntegral_indicator_timeComponent_le` : take an orbit in
  the causal future of the origin. Cut a square-integrable wave function off at time component
  `r`, a real bound. Its field solves the Klein–Gordon equation. The measure gives finite measure
  to the four-momenta below the cut-off.
- `Lorentz.ISL2C.dense_contDiff_and_dAlembertian_planeWaveIntegral_eq_smul` : take an orbit in
  the causal future of the origin. Let the measure give finite measure to the four-momenta below
  every energy cut-off. The states whose fields are smooth solutions of the Klein–Gordon equation
  are dense.
- `Lorentz.ISL2C.dense_contDiff_and_dAlembertian_planeWaveIntegral_massiveOrbitMeasure_eq_smul` :
  the same on the positive-energy mass shell, with the measure `d³p / (2 p⁰)`.
- `Lorentz.ISL2C.dense_contDiff_and_dAlembertian_planeWaveIntegral_masslessOrbitMeasure_eq_zero` :
  on the positive-energy massless shell, with the measure `d³p / (2 ‖p‖)`, the states whose fields
  are smooth solutions of the wave equation are dense.
- `Lorentz.ISL2C.planeWaveIntegral_momentumReversal` : reversing the momenta of the wave function
  reflects its field in space.
- `Lorentz.ISL2C.planeWaveIntegral_star_momentumReversal` : reversing the momenta of the wave
  function and conjugating it conjugates its field and reverses it in time.

## iii. Table of contents

- A. The plane-wave integral
- B. Poincaré covariance
- C. Derivatives and the Klein–Gordon equation
- D. The field determines the wave function
- E. The field determines the wave function on the massless shell
- F. Real fields on the massless shell
- G. Real fields on the massive shell
- H. States of bounded energy
- I. Momentum reversal

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the remark that the Fourier transform of a wave function on a mass
  shell obeys the Klein–Gordon equation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Klein–Gordon equation, section Plane-wave solutions, the general solution as an
  integral of plane waves with the measure `d³p / (2 E)`.
  <https://en.wikipedia.org/wiki/Klein%E2%80%93Gordon_equation#Plane-wave_solutions>.
  [ref: wikipedia_klein_gordon_equation]
* Wikipedia, Fourier transform, section Lebesgue integrable functions, the Fourier transform is
  one-to-one on integrable functions.
  <https://en.wikipedia.org/wiki/Fourier_transform#Lebesgue_integrable_functions>.
  [ref: wikipedia_fourier_transform]
* Wikipedia, Fourier transform, section Differentiation, multiplying a function by a power of
  the variable corresponds to differentiating its Fourier transform.
  <https://en.wikipedia.org/wiki/Fourier_transform#Differentiation>.
  [ref: wikipedia_fourier_transform]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory
open Lorentz.Vector (minkowskiProduct minkowskiProduct_basis_right
  minkowskiProduct_toCoord_minkowskiMatrix)
open scoped Lorentz.Vector

variable {q : Vector 3}

/-!

## A. The plane-wave integral

-/

/-- The plane-wave integral of the spin-zero wave function `ψ` on the momentum orbit of `q`. At the
event `x` it is the superposition `∫ ψ k * SpaceTime.planeWave ℏ k x dν(k)` of the plane waves of
the momenta on the orbit. Here `ν` is a measure on the orbit and `ℏ` is the reduced Planck
constant. The integral is zero by convention if the integrand is not integrable. -/
def planeWaveIntegral (ℏ : ℝ) (ν : Measure (MulAction.orbit (restricted 3) q))
    (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) : ℂ :=
  ∫ k, ψ k * SpaceTime.planeWave ℏ k x ∂ν

variable (ℏ : ℝ) (ν : Measure (MulAction.orbit (restricted 3) q))

/-- The plane-wave integral is the integral of the wave function times the plane waves. -/
lemma planeWaveIntegral_def (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ ν ψ x = ∫ k, ψ k * SpaceTime.planeWave ℏ k x ∂ν := rfl

/-- With the counting measure on the orbit, the field of a wave function `ψ` that vanishes outside a
finite set `s` of momenta is the sum of the plane waves of these momenta, weighted by `ψ`. -/
lemma planeWaveIntegral_count_eq_sum {ψ : MulAction.orbit (restricted 3) q → ℂ}
    {s : Finset (MulAction.orbit (restricted 3) q)} (hs : Function.support ψ ⊆ s)
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ Measure.count ψ x = ∑ k ∈ s, ψ k * SpaceTime.planeWave ℏ k x := by
  have hint : IntegrableOn (fun k => ψ k * SpaceTime.planeWave ℏ k x) s Measure.count := by
    rw [← Set.biUnion_of_singleton (s : Set (MulAction.orbit (restricted 3) q))]
    exact integrableOn_finset_iUnion.mpr fun _ _ =>
      integrableOn_singleton (hx := by simp)
  rw [planeWaveIntegral_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
    fun k hk => by rw [Function.notMem_support.mp fun h => hk (hs h), zero_mul],
    setIntegral_finset s hint]
  simp

/-- An integrable wave function times the plane waves is integrable at each event `x`. Plane waves
are pure phases, so they do not change the modulus of the wave function. -/
lemma integrable_mul_planeWave {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ ν)
    (x : SpaceTime 3) : Integrable (fun k => ψ k * SpaceTime.planeWave ℏ k x) ν :=
  hψ.norm.mono' (hψ.aestronglyMeasurable.mul
    ((SpaceTime.continuous_planeWave_momentum ℏ x).comp
      continuous_subtypeVal).aestronglyMeasurable)
    (ae_of_all _ fun k => by simp)

/-- The field is bounded: at every event its modulus is at most the integral of the modulus of the
wave function. -/
lemma norm_planeWaveIntegral_le (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    ‖planeWaveIntegral ℏ ν ψ x‖ ≤ ∫ k, ‖ψ k‖ ∂ν := by
  rw [planeWaveIntegral_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

/-- Two wave functions that agree almost everywhere have the same plane-wave integral. -/
lemma planeWaveIntegral_congr_ae {ψ φ : MulAction.orbit (restricted 3) q → ℂ} (h : ψ =ᵐ[ν] φ) :
    planeWaveIntegral ℏ ν ψ = planeWaveIntegral ℏ ν φ :=
  funext fun _ => integral_congr_ae (h.mono fun _ hk => congrArg (· * _) hk)

/-- The superposition principle: the plane-wave integral of the sum of two integrable wave
functions is the sum of their plane-wave integrals. -/
lemma planeWaveIntegral_add {ψ φ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ ν)
    (hφ : Integrable φ ν) :
    planeWaveIntegral ℏ ν (ψ + φ) = planeWaveIntegral ℏ ν ψ + planeWaveIntegral ℏ ν φ := by
  funext x
  simp only [planeWaveIntegral_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_planeWave ℏ ν hψ x) (integrable_mul_planeWave ℏ ν hφ x)

/-- Multiplying the wave function by the complex number `a` multiplies its plane-wave integral by
`a`. -/
lemma planeWaveIntegral_smul (a : ℂ) (ψ : MulAction.orbit (restricted 3) q → ℂ) :
    planeWaveIntegral ℏ ν (a • ψ) = a • planeWaveIntegral ℏ ν ψ := by
  funext x
  simp only [planeWaveIntegral_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul a _

/-- The plane-wave integral of the difference of two integrable wave functions is the difference
of their plane-wave integrals. -/
lemma planeWaveIntegral_sub {ψ φ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ ν)
    (hφ : Integrable φ ν) :
    planeWaveIntegral ℏ ν (ψ - φ) = planeWaveIntegral ℏ ν ψ - planeWaveIntegral ℏ ν φ := by
  rw [sub_eq_add_neg, planeWaveIntegral_add ℏ ν hψ hφ.neg, ← neg_one_smul ℂ φ,
    planeWaveIntegral_smul, neg_one_smul, sub_eq_add_neg]

/-- The superposition principle for finitely many integrable wave functions `φ i`, one for each
`i` in the finite set `t`. The plane-wave integral of their sum is the sum of their plane-wave
integrals. -/
lemma planeWaveIntegral_finsetSum {ι : Type*} (t : Finset ι)
    {φ : ι → MulAction.orbit (restricted 3) q → ℂ} (hφ : ∀ i ∈ t, Integrable (φ i) ν) :
    planeWaveIntegral ℏ ν (∑ i ∈ t, φ i) = ∑ i ∈ t, planeWaveIntegral ℏ ν (φ i) := by
  funext x
  simp only [planeWaveIntegral_def, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum t fun i hi => integrable_mul_planeWave ℏ ν (hφ i hi) x

/-!

## B. Poincaré covariance

-/

/-- The plane-wave integral is a scalar field. Transform the spin-zero wave function `ψ` by the
Poincaré transformation `g`, using any standard Lorentz transformations `L`. Its plane-wave
integral at the event `x` is the old one at the event `g⁻¹ • x`, which `g` moves to `x`. This
holds for every wave function. The measure `ν` must be Lorentz invariant, so that relabelling the
momenta does not change the integral. The translation phase of each momentum is absorbed into
its plane wave. -/
lemma planeWaveIntegral_inducedRepresentation_trivial
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) ν]
    (L : StandardLorentzTransformation q) (g : ISL2C) (ψ : MulAction.orbit (restricted 3) q → ℂ)
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ ν (inducedRepresentation ℏ L (Representation.trivial ℂ _ ℂ) g ψ) x =
      planeWaveIntegral ℏ ν ψ (g⁻¹ • x) := by
  rw [planeWaveIntegral_def, planeWaveIntegral_def,
    ← integral_smul_eq_self (μ := ν) _ (g := toRestrictedLorentzGroup g.lorentz)]
  congr 1
  funext k
  have hk : toRestrictedLorentzGroup g⁻¹.lorentz • (toRestrictedLorentzGroup g.lorentz • k) =
      k := by
    rw [lorentz_inv, map_inv, inv_smul_smul]
  have hk' : toRestrictedLorentzGroup g⁻¹.lorentz •
      ((toRestrictedLorentzGroup g.lorentz • k : MulAction.orbit (restricted 3) q) : Vector 3) =
      k := congrArg Subtype.val hk
  have he : ((toRestrictedLorentzGroup g.lorentz • k : MulAction.orbit (restricted 3) q) :
      Vector 3) = momentumAction.smul g k := by
    rw [MulAction.orbit.coe_smul, momentumAction_smul]
  rw [inducedRepresentation_trivial_apply, hk, hk', smul_eq_mul,
    mul_comm (translationPhase ℏ g k : ℂ), mul_assoc, he, coe_translationPhase_mul_planeWave]

/-- Translate the wave function `ψ` by the spacetime displacement `a`, through the induced
representation with any representation `D` of the little group on `ℂ`. The field of the new wave
function at the event `x` is the old field at `x - a`. -/
lemma planeWaveIntegral_inducedRepresentation_ofTranslation (L : StandardLorentzTransformation q)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
      ℂ) (a : SpaceTime 3) (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ ν (inducedRepresentation ℏ L D (ofTranslation a) ψ) x =
      planeWaveIntegral ℏ ν ψ (x - a) := by
  rw [planeWaveIntegral_def, planeWaveIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [inducedRepresentation_ofTranslation_apply, smul_eq_mul,
    ← translationPhase_ofTranslation, coe_translationPhase_ofTranslation,
    SpaceTime.planeWave_sub]
  ring

/-- The plane-wave integral of a one-particle state of spin zero transforms as a scalar field.
Transform the state `f` of the Hilbert space `Lp ℂ 2 ν` by the Poincaré transformation `g`, with
the unitary induced representation of spin zero. Its plane-wave integral at the event `x` is the
old one at the event `g⁻¹ • x`. For a state that is also integrable this is its spacetime field.
Otherwise the integral is zero by convention. -/
lemma planeWaveIntegral_inducedUnitaryRepresentation_trivial
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) ν]
    (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1) (g : ISL2C)
    (f : Lp ℂ 2 ν) (x : SpaceTime 3) :
    planeWaveIntegral ℏ ν (inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ ℂ)
      continuous_snd (fun _ _ => rfl) ν g f) x = planeWaveIntegral ℏ ν f (g⁻¹ • x) := by
  rw [← planeWaveIntegral_inducedRepresentation_trivial ℏ ν L g, planeWaveIntegral_congr_ae ℏ ν
    (coeFn_inducedUnitaryRepresentation ℏ L hL (Representation.trivial ℂ _ ℂ) continuous_snd
      (fun _ _ => rfl) ν g f)]

/-!

## C. Derivatives and the Klein–Gordon equation

-/

/-- Let `ψ` be the spin-zero wave function and `k` a four-momentum on the orbit. The derivative of
the plane wave of `k`, weighted by `ψ k`, is bounded by a constant times `‖k‖ * ‖ψ k‖`, at every
event. Here `‖k‖` is the Euclidean norm of the four-momentum. -/
private lemma norm_smul_planeWave_smul_le (ψ : MulAction.orbit (restricted 3) q → ℂ)
    (k : MulAction.orbit (restricted 3) q) (x : SpaceTime 3) :
    ‖ψ k • (SpaceTime.planeWave ℏ k x • (-(Complex.I / ℏ)) •
      (Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3))))‖ ≤
      ‖minkowskiProduct (d := 3)‖ * |ℏ|⁻¹ * (‖(k : Vector 3)‖ * ‖ψ k‖) := by
  have h1 : ‖Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3))‖ ≤
      ‖minkowskiProduct (d := 3)‖ * ‖(k : Vector 3)‖ :=
    (Complex.ofRealCLM.opNorm_comp_le _).trans
      (by rw [Complex.ofRealCLM_norm, one_mul]; exact minkowskiProduct.le_opNorm _)
  rw [norm_smul, norm_smul, norm_smul, SpaceTime.norm_planeWave, norm_neg, norm_div,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  calc ‖ψ k‖ * (1 / |ℏ| * ‖Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3))‖)
      ≤ ‖ψ k‖ * (1 / |ℏ| * (‖minkowskiProduct (d := 3)‖ * ‖(k : Vector 3)‖)) := by gcongr
    _ = _ := by ring

/-- Let `ψ` be an integrable spin-zero wave function, and `k` the four-momentum on the orbit. If
`‖k‖ * ‖ψ k‖` is integrable, so are the derivatives of the weighted plane waves at the event
`x`. -/
private lemma integrable_smul_planeWave_smul {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖) ν)
    (x : SpaceTime 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) q => ψ k •
      (SpaceTime.planeWave ℏ k x • (-(Complex.I / ℏ)) •
        (Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3))))) ν := by
  refine (hψ'.const_mul _).mono' (hψ.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable
    ?_)) (ae_of_all _ fun k => norm_smul_planeWave_smul_le ℏ ψ k x)
  have h : Continuous fun k : Vector 3 => Complex.ofRealCLM.comp (minkowskiProduct k) :=
    (ContinuousLinearMap.compL ℝ (Vector 3) ℝ ℂ Complex.ofRealCLM).continuous.comp
      minkowskiProduct.continuous
  exact ((SpaceTime.continuous_planeWave_momentum ℏ x).comp continuous_subtypeVal).smul
    ((h.comp continuous_subtypeVal).const_smul (-(Complex.I / ℏ)))

/-- Let `ψ` be the spin-zero wave function, and `k` the four-momentum on the orbit. The plane-wave
integral is differentiable if `ψ` and `‖k‖ * ‖ψ k‖` are integrable. Its derivative at the event
`x` is the integral of the derivatives of the weighted plane waves. -/
lemma hasFDerivAt_planeWaveIntegral {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖) ν)
    (x : SpaceTime 3) :
    HasFDerivAt (planeWaveIntegral ℏ ν ψ)
      (∫ k, ψ k • (SpaceTime.planeWave ℏ k x • (-(Complex.I / ℏ)) •
        (Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3)))) ∂ν) x := by
  have hd (k : MulAction.orbit (restricted 3) q) (y : SpaceTime 3) :
      HasFDerivAt (fun y => ψ k * SpaceTime.planeWave ℏ k y)
        (ψ k • (SpaceTime.planeWave ℏ k y • (-(Complex.I / ℏ)) •
        (Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3))))) y := by
    have h := (SpaceTime.hasFDerivAt_planeWave ℏ k y).const_mul (ψ k)
    exact h
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (x₀ := x) (s := Set.univ)
    (F := fun y k => ψ k * SpaceTime.planeWave ℏ k y)
    (F' := fun y k => ψ k • (SpaceTime.planeWave ℏ k y • (-(Complex.I / ℏ)) •
        (Complex.ofRealCLM.comp (minkowskiProduct (k : Vector 3)))))
    (bound := fun k => ‖minkowskiProduct (d := 3)‖ * |ℏ|⁻¹ * (‖(k : Vector 3)‖ * ‖ψ k‖))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (integrable_mul_planeWave ℏ ν hψ y).aestronglyMeasurable)
    (integrable_mul_planeWave ℏ ν hψ x)
    (integrable_smul_planeWave_smul ℏ ν hψ hψ' x).aestronglyMeasurable
    (ae_of_all _ fun k y _ => norm_smul_planeWave_smul_le ℏ ψ k y) (hψ'.const_mul _)
    (ae_of_all _ fun k y _ => hd k y)
  exact h

/-- Let `ψ` be the spin-zero wave function, and `k` the four-momentum on the orbit. The plane-wave
integral is differentiable if `ψ` and `‖k‖ * ‖ψ k‖` are integrable. -/
lemma differentiable_planeWaveIntegral {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖) ν) :
    Differentiable ℝ (planeWaveIntegral ℏ ν ψ) :=
  fun x => (hasFDerivAt_planeWaveIntegral ℏ ν hψ hψ' x).differentiableAt

/-- The derivative of the plane-wave integral along the coordinate `μ` is again a plane-wave
integral. The wave function `ψ` is multiplied by `-I/ℏ` times the covariant component
`minkowskiMatrix μ μ * k μ` of the four-momentum `k` on the orbit. Here `I` is the imaginary unit
and `ℏ` the reduced Planck constant. This needs `ψ` and `‖k‖ * ‖ψ k‖` to be integrable. So the
momentum operator `I ℏ ∂_ μ` acts on the field by multiplying the wave function by the covariant
momentum. -/
lemma deriv_planeWaveIntegral (μ : Fin 1 ⊕ Fin 3) {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖) ν) :
    SpaceTime.deriv μ (planeWaveIntegral ℏ ν ψ) = planeWaveIntegral ℏ ν
      (fun k => -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) * ψ k) := by
  funext x
  rw [SpaceTime.deriv_eq, (hasFDerivAt_planeWaveIntegral ℏ ν hψ hψ' x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_smul_planeWave_smul ℏ ν hψ hψ' x),
    planeWaveIntegral_def]
  congr 1
  funext k
  simp [minkowskiProduct_basis_right]
  ring

/-- Differentiating the real part of the plane-wave integral of the wave function `ψ` along the
coordinate `μ` multiplies `ψ` by `-I/ℏ` times the covariant momentum `minkowskiMatrix μ μ * k μ`,
provided `ψ` and `‖k‖ * ‖ψ k‖` are integrable. Here `k` is the four-momentum on the orbit, `I`
the imaginary unit and `ℏ` the reduced Planck constant. -/
lemma deriv_re_planeWaveIntegral (μ : Fin 1 ⊕ Fin 3) {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖) ν) :
    SpaceTime.deriv μ (fun x => (planeWaveIntegral ℏ ν ψ x).re) = fun x => (planeWaveIntegral ℏ ν
      (fun k => -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) * ψ k) x).re := by
  have h : (fun x => (planeWaveIntegral ℏ ν ψ x).re) = Complex.reCLM ∘ planeWaveIntegral ℏ ν ψ :=
    rfl
  rw [h, SpaceTime.deriv_clm_comp _ _ (differentiable_planeWaveIntegral ℏ ν hψ hψ'),
    deriv_planeWaveIntegral ℏ ν μ hψ hψ']
  funext x
  simp only [Function.comp_apply, Complex.reCLM_apply]

/-- Multiplying by `-I/ℏ` times the covariant component `minkowskiMatrix μ μ * k μ` of the momentum
`k` multiplies the modulus by at most `‖k‖ / |ℏ|`. Here `I` is the imaginary unit and `ℏ` the
reduced Planck constant. -/
private lemma norm_mul_mul_le (μ : Fin 1 ⊕ Fin 3) (k : MulAction.orbit (restricted 3) q) (z : ℂ) :
    ‖-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) * z‖ ≤
      |ℏ|⁻¹ * (‖(k : Vector 3)‖ * ‖z‖) := by
  have hη : |minkowskiMatrix μ μ| = 1 := (abs_eq zero_le_one).2
    (mul_self_eq_one_iff.1 (minkowskiMatrix.η_apply_mul_η_apply_diag μ))
  rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hη, one_mul, one_div, mul_assoc]
  gcongr
  exact Lorentz.Vector.abs_component_le_norm _ μ

/-- Let `ψ` be the spin-zero wave function and `k` the four-momentum on the orbit. If `ψ` and
`‖k‖ * ‖ψ k‖` are integrable, so is the wave function of the derivative along the coordinate `μ`
in `deriv_planeWaveIntegral`. It is `ψ` multiplied by `-I/ℏ` times the covariant component
`minkowskiMatrix μ μ * k μ` of the four-momentum. Here `I` is the imaginary unit and `ℏ` the
reduced Planck constant. -/
lemma integrable_neg_I_div_mul_mul (μ : Fin 1 ⊕ Fin 3) {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖) ν) :
    Integrable (fun k : MulAction.orbit (restricted 3) q =>
      -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) * ψ k) ν :=
  (hψ'.const_mul |ℏ|⁻¹).mono'
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
      ((Lorentz.Vector.coordCLM μ).continuous.comp
        continuous_subtypeVal)))).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (ae_of_all _ fun k => norm_mul_mul_le ℏ μ k (ψ k))

/-- Let `ψ` be the spin-zero wave function and `k` the four-momentum on the orbit. If `ψ` and
`‖k‖ ^ 2 * ‖ψ k‖` are integrable, then so is `‖k‖` times the modulus of the wave function of the
derivative along the coordinate `μ` in `deriv_planeWaveIntegral`. So the derivative of the field
can be differentiated again. -/
lemma integrable_norm_mul_norm_neg_I_div_mul_mul (μ : Fin 1 ⊕ Fin 3)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ ν)
    (hψ₂ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Vector 3)‖ ^ 2 * ‖ψ k‖) ν) :
    Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ *
      ‖-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) * ψ k‖) ν := by
  have hm := Lorentz.Vector.aestronglyMeasurable_norm_orbit ν
  have h1 := integrable_neg_I_div_mul_mul ℏ ν μ hψ (hψ.mul_norm_of_integrable_sq_mul_norm hm hψ₂)
  refine (hψ₂.const_mul |ℏ|⁻¹).mono' (hm.mul h1.aestronglyMeasurable.norm)
    (ae_of_all _ fun k => ?_)
  rw [norm_mul _ ‖_‖, norm_norm, norm_norm]
  exact (mul_le_mul_of_nonneg_left (norm_mul_mul_le ℏ μ k (ψ k))
    (norm_nonneg (k : Vector 3))).trans_eq (by ring)

/-- The second derivative of the plane-wave integral along the coordinate `μ` multiplies the wave
function `ψ` by `-(k μ / ℏ)²`, where `k μ` is the `μ` component of the four-momentum `k` on the
orbit. This needs `ψ` and `‖k‖ ^ 2 * ‖ψ k‖` to be integrable. Then `‖k‖ * ‖ψ k‖` is integrable
too, so the field can also be differentiated once. -/
lemma deriv_deriv_planeWaveIntegral (μ : Fin 1 ⊕ Fin 3)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ ν)
    (hψ₂ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Vector 3)‖ ^ 2 * ‖ψ k‖) ν) :
    SpaceTime.deriv μ (SpaceTime.deriv μ (planeWaveIntegral ℏ ν ψ)) =
      planeWaveIntegral ℏ ν (fun k => (-(((k : Vector 3) μ / ℏ) ^ 2 : ℝ) : ℂ) * ψ k) := by
  have h₁ := hψ.mul_norm_of_integrable_sq_mul_norm
    (Lorentz.Vector.aestronglyMeasurable_norm_orbit ν) hψ₂
  rw [deriv_planeWaveIntegral ℏ ν μ hψ h₁, deriv_planeWaveIntegral ℏ ν μ
    (integrable_neg_I_div_mul_mul ℏ ν μ hψ h₁) (integrable_norm_mul_norm_neg_I_div_mul_mul ℏ ν μ
      hψ hψ₂)]
  congr 1
  funext k
  have hη : (minkowskiMatrix μ μ : ℂ) * minkowskiMatrix μ μ = 1 := by
    exact_mod_cast minkowskiMatrix.η_apply_mul_η_apply_diag μ
  push_cast
  linear_combination (((k : Vector 3) μ : ℂ) ^ 2 * ψ k / ℏ ^ 2) *
    (minkowskiMatrix μ μ ^ 2 * Complex.I_sq - hη)

/-- The plane-wave integral solves the Klein–Gordon equation. The d'Alembertian sends the field to
`-⟪q, q⟫ₘ / ℏ²` times itself. Every momentum on the orbit of `q` has the same square
`⟪q, q⟫ₘ`, so each plane wave solves the same equation. On a mass shell, `⟪q, q⟫ₘ` is the square
of the product of the mass and the speed of light. This needs the wave function `ψ` and
`‖k‖ ^ 2 * ‖ψ k‖` to be integrable, where `k` is the four-momentum on the orbit. Then the field
can be differentiated twice under the integral sign. -/
lemma dAlembertian_planeWaveIntegral {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ₂ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Vector 3)‖ ^ 2 * ‖ψ k‖) ν) :
    SpaceTime.dAlembertian (planeWaveIntegral ℏ ν ψ) =
      (-(⟪q, q⟫ₘ / ℏ ^ 2)) • planeWaveIntegral ℏ ν ψ := by
  have hi (μ : Fin 1 ⊕ Fin 3) : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      (-(((k : Vector 3) μ / ℏ) ^ 2 : ℝ) : ℂ) * ψ k) ν :=
    (hψ₂.const_mul (ℏ ^ 2)⁻¹).mono'
      ((Complex.continuous_ofReal.comp ((((Lorentz.Vector.coordCLM μ).continuous.comp
        continuous_subtypeVal).div_const ℏ).pow 2)).neg.aestronglyMeasurable.mul
        hψ.aestronglyMeasurable)
      (ae_of_all _ fun k => by
        have hk : ((k : Vector 3) μ) ^ 2 ≤ ‖(k : Vector 3)‖ ^ 2 :=
          sq_le_sq' (abs_le.mp (Lorentz.Vector.abs_component_le_norm _ μ)).1
            (abs_le.mp (Lorentz.Vector.abs_component_le_norm _ μ)).2
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_pow, sq_abs, div_pow,
          div_eq_inv_mul, mul_assoc]
        gcongr)
  funext x
  simp only [SpaceTime.dAlembertian_apply, deriv_deriv_planeWaveIntegral ℏ ν _ hψ hψ₂,
    planeWaveIntegral_def, Pi.smul_apply]
  simp_rw [← integral_smul]
  rw [← integral_finsetSum (f := fun μ (k : MulAction.orbit (restricted 3) q) =>
    minkowskiMatrix μ μ • ((-(((k : Vector 3) μ / ℏ) ^ 2 : ℝ) : ℂ) * ψ k *
      SpaceTime.planeWave ℏ k x)) _
    fun μ _ => (integrable_mul_planeWave ℏ ν (hi μ) x).smul
      (minkowskiMatrix μ μ)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [← Lorentz.Vector.minkowskiProduct_self_eq_of_mem_orbit k.2,
    minkowskiProduct_toCoord_minkowskiMatrix, Finset.sum_div, ← Finset.sum_neg_distrib,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The plane-wave integral of the wave function `ψ` is `N` times continuously differentiable
when `‖k‖ ^ n * ‖ψ k‖` is integrable for every natural number `n ≤ N`, that is when `ψ` has finite
moments up to order `N`. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean
norm. -/
lemma contDiff_planeWaveIntegral {N : ℕ∞} {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : ∀ n : ℕ, n ≤ N → Integrable
      (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ ^ n * ‖ψ k‖) ν) :
    ContDiff ℝ N (planeWaveIntegral ℏ ν ψ) := by
  have he := MeasurableEmbedding.subtypeVal (Lorentz.Vector.measurableSet_orbit q)
  set f : Vector 3 → ℂ := Function.extend Subtype.val ψ 0
  have hf (k : MulAction.orbit (restricted 3) q) : f k = ψ k :=
    Subtype.val_injective.extend_apply ψ 0 k
  set B : Vector 3 →L[ℝ] SpaceTime 3 →L[ℝ] ℝ := (2 * Real.pi * ℏ)⁻¹ • minkowskiProduct
  have h : planeWaveIntegral ℏ ν ψ =
      VectorFourier.fourierIntegral Real.fourierChar (ν.map Subtype.val) B.toLinearMap₁₂ f := by
    funext x
    rw [VectorFourier.fourierIntegral, he.integral_map, planeWaveIntegral_def]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have hB : B.toLinearMap₁₂ k x = (2 * Real.pi * ℏ)⁻¹ * ⟪(k : Vector 3), x⟫ₘ := by simp [B]
    beta_reduce
    rw [hf, SpaceTime.planeWave_def, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      mul_comm, hB, ← Complex.ofReal_neg]
    congr 4
    rcases eq_or_ne ℏ 0 with rfl | hℏ
    · simp
    field_simp [Real.pi_ne_zero]
  rw [h]
  refine VectorFourier.contDiff_fourierIntegral B fun n hn => ?_
  rw [he.integrable_map_iff]
  simpa [Function.comp_def, hf] using hψ n hn

/-- The plane-wave integral of an integrable wave function `ψ` is twice continuously
differentiable when `‖k‖ ^ 2 * ‖ψ k‖` is integrable too. These are the hypotheses of the
Klein–Gordon equation `dAlembertian_planeWaveIntegral`. Here `k` is the four-momentum on the orbit
and `‖k‖` its Euclidean norm. -/
lemma contDiff_two_planeWaveIntegral {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ ν)
    (hψ₂ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Vector 3)‖ ^ 2 * ‖ψ k‖) ν) :
    ContDiff ℝ 2 (planeWaveIntegral ℏ ν ψ) := by
  refine contDiff_planeWaveIntegral ℏ ν fun n hn => ?_
  have hn' : n ≤ 2 := by exact_mod_cast hn
  interval_cases n
  · simpa using hψ.norm
  · simpa using hψ.mul_norm_of_integrable_sq_mul_norm (Vector.aestronglyMeasurable_norm_orbit ν) hψ₂
  · exact hψ₂

/-!

## D. The field determines the wave function

-/

section MassiveOrbit

open Lorentz.Vector (massiveOrbitMeasure massiveOrbitEquiv)

variable {ℏ} (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

open scoped FourierTransform

/-- At each spatial wave vector `w`, the spatial Fourier transform of the wave function `ψ`
divided by `2 √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)`, for spatial momentum `p`, equals the field at a time-zero
event. This event depends only on `w` and the reduced Planck constant `ℏ`. Here `q` is the
future timelike reference momentum of the orbit. Then `√(‖p‖ ^ 2 + ⟪q, q⟫ₘ)` is the time
component of the four-momentum on the positive-energy mass shell. -/
lemma exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_massiveOrbitMeasure
    (hℏ : ℏ ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    ∃ x : SpaceTime 3, x.timeComponent = 0 ∧ ∀ ψ : MulAction.orbit (restricted 3) q → ℂ,
      𝓕 (fun p : EuclideanSpace ℝ (Fin 3) =>
        (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) • ψ (massiveOrbitEquiv hm ht p)) w =
        planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) ψ x := by
  obtain ⟨x, hx0, hx⟩ := SpaceTime.exists_timeComponent_eq_zero_forall_planeWave_eq ℏ hℏ w
  refine ⟨x, hx0, fun ψ => ?_⟩
  rw [Real.fourier_eq', planeWaveIntegral_def, Lorentz.Vector.integral_massiveOrbitMeasure]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  beta_reduce
  rw [hx, Lorentz.Vector.spatialPart_massiveOrbitEquiv]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

/-- The plane-wave integral at time zero determines the wave function on the positive-energy mass
shell. Here `ψ` is an integrable spin-zero wave function on the orbit of the reference momentum
`q`. The measure is the invariant measure `d³p / (2 p⁰)` of `Lorentz.Vector.massiveOrbitMeasure`.
If the field vanishes at every event of time component zero, then `ψ` vanishes almost everywhere.
At time zero the field is the spatial Fourier transform of `ψ / (2 p⁰)` in the spatial momentum
`p`, with `p⁰` the time component of the four-momentum. So this is the uniqueness of the Fourier
transform. It needs a nonzero reduced Planck constant `ℏ`. -/
lemma ae_eq_zero_of_planeWaveIntegral_eq_zero (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ (massiveOrbitMeasure hm ht))
    (h : ∀ x : SpaceTime 3, x.timeComponent = 0 →
      planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) ψ x = 0) :
    ψ =ᵐ[massiveOrbitMeasure hm ht] 0 := by
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
    (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) • ψ (massiveOrbitEquiv hm ht p) with hF
  have hFi : Integrable F := (Lorentz.Vector.integrable_massiveOrbitMeasure_iff hm ht).1 hψ
  have hF0 : F =ᵐ[volume] 0 := hFi.ae_eq_zero_of_fourier_eq_zero fun w => by
    obtain ⟨x, hx0, hx⟩ :=
      exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_massiveOrbitMeasure hm ht hℏ w
    exact (hx ψ).trans (h x hx0)
  rw [Filter.EventuallyEq, Lorentz.Vector.ae_massiveOrbitMeasure_iff hm ht]
  filter_upwards [hF0] with p hp
  rw [hF, Pi.zero_apply, smul_eq_zero] at hp
  exact hp.resolve_left (by positivity)

/-- A spin-zero wave function on the positive-energy mass shell is determined by its field. Two
integrable wave functions give the same plane-wave integral if and only if they agree almost
everywhere. The measure is the invariant measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`. It needs a nonzero reduced Planck constant `ℏ`. -/
lemma planeWaveIntegral_inj (hℏ : ℏ ≠ 0) {ψ φ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ (massiveOrbitMeasure hm ht))
    (hφ : Integrable φ (massiveOrbitMeasure hm ht)) :
    planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) ψ =
      planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) φ ↔ ψ =ᵐ[massiveOrbitMeasure hm ht] φ :=
  ⟨fun h => (sub_ae_eq_zero _ _).1 <|
    ae_eq_zero_of_planeWaveIntegral_eq_zero hm ht hℏ (hψ.sub hφ) fun x _ => by
      rw [planeWaveIntegral_sub ℏ _ hψ hφ, h, sub_self, Pi.zero_apply],
    planeWaveIntegral_congr_ae ℏ _⟩

end MassiveOrbit

/-!

## E. The field determines the wave function on the massless shell

-/

section MasslessOrbit

open Lorentz.Vector (masslessOrbitMeasure masslessOrbitEquiv)

variable {ℏ} (hm : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

open scoped FourierTransform

/-- At each spatial wave vector `w`, the spatial Fourier transform of the wave function `ψ`
divided by `2 ‖p‖`, for spatial momentum `p`, equals the field at a time-zero event that depends
only on `w` and the reduced Planck constant `ℏ`. -/
lemma exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_masslessOrbitMeasure
    (hℏ : ℏ ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    ∃ x : SpaceTime 3, x.timeComponent = 0 ∧ ∀ ψ : MulAction.orbit (restricted 3) q → ℂ,
      𝓕 (fun p : EuclideanSpace ℝ (Fin 3) => if hp : p = 0 then 0 else
        (1 / (2 * ‖p‖)) • ψ (masslessOrbitEquiv hm ht ⟨p, hp⟩)) w =
        planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) ψ x := by
  obtain ⟨x, hx0, hx⟩ := SpaceTime.exists_timeComponent_eq_zero_forall_planeWave_eq ℏ hℏ w
  refine ⟨x, hx0, fun ψ => ?_⟩
  rw [Real.fourier_eq', planeWaveIntegral_def, Lorentz.Vector.integral_masslessOrbitMeasure]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceDIte, hx, Lorentz.Vector.spatialPart_masslessOrbitEquiv,
      Complex.real_smul, smul_eq_mul]
    ring

/-- If the field vanishes at time zero, its integrable wave function on the positive-energy
massless shell vanishes almost everywhere for nonzero reduced Planck constant. -/
lemma ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ (masslessOrbitMeasure hm ht))
    (h : ∀ x : SpaceTime 3, x.timeComponent = 0 →
      planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) ψ x = 0) :
    ψ =ᵐ[masslessOrbitMeasure hm ht] 0 := by
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => if hp : p = 0 then 0 else
    (1 / (2 * ‖p‖)) • ψ (masslessOrbitEquiv hm ht ⟨p, hp⟩) with hF
  have hFi : Integrable F := (Lorentz.Vector.integrable_masslessOrbitMeasure_iff hm ht).1 hψ
  have hF0 : F =ᵐ[volume] 0 := hFi.ae_eq_zero_of_fourier_eq_zero fun w => by
    obtain ⟨x, hx0, hx⟩ :=
      exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_masslessOrbitMeasure hm ht hℏ w
    exact (hx ψ).trans (h x hx0)
  rw [Filter.EventuallyEq, Lorentz.Vector.ae_masslessOrbitMeasure_iff hm ht]
  filter_upwards [hF0] with p hp hp0
  simp only [hF, hp0, ↓reduceDIte, Pi.zero_apply, smul_eq_zero] at hp
  exact hp.resolve_left (one_div_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hp0)))

/-- For nonzero reduced Planck constant, two integrable wave functions on the positive-energy
massless shell give the same field exactly when they agree almost everywhere. -/
lemma planeWaveIntegral_masslessOrbitMeasure_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ (masslessOrbitMeasure hm ht))
    (hφ : Integrable φ (masslessOrbitMeasure hm ht)) :
    planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) ψ =
      planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) φ ↔
      ψ =ᵐ[masslessOrbitMeasure hm ht] φ :=
  ⟨fun h => (sub_ae_eq_zero _ _).1 <|
    ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero hm ht hℏ (hψ.sub hφ) fun x _ => by
      rw [planeWaveIntegral_sub ℏ _ hψ hφ, h, sub_self, Pi.zero_apply],
    planeWaveIntegral_congr_ae ℏ _⟩

/-!

## F. Real fields on the massless shell

A real field, such as the electromagnetic potential, is the real part of a plane-wave integral.
The complex conjugate of a positive-frequency plane wave is a negative-frequency one. At time
zero, the real part mixes the wave function at the spatial momentum `p` with the conjugate wave
function at `-p`. The time derivative separates them again, since the two plane waves oscillate with
opposite frequencies.

-/

/-- Let `ψ` be an integrable wave function on the positive-energy massless shell, and let the
reduced Planck constant be nonzero. If the real part of its field vanishes at time zero, then for
almost every nonzero spatial momentum `p` the wave function at `p` is minus the complex conjugate
of the wave function at `-p`. -/
lemma ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero
    (hℏ : ℏ ≠ 0) {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ (masslessOrbitMeasure hm ht))
    (h : ∀ x : SpaceTime 3, x.timeComponent = 0 →
      (planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) ψ x).re = 0) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 3), ∀ hp : p ≠ 0,
      ψ (masslessOrbitEquiv hm ht ⟨p, hp⟩) +
        starRingEnd ℂ (ψ (masslessOrbitEquiv hm ht ⟨-p, neg_ne_zero.2 hp⟩)) = 0 := by
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => if hp : p = 0 then 0 else
    (1 / (2 * ‖p‖)) • ψ (masslessOrbitEquiv hm ht ⟨p, hp⟩) with hF
  have hFi : Integrable F := (Lorentz.Vector.integrable_masslessOrbitMeasure_iff hm ht).1 hψ
  have h0 := hFi.ae_add_conj_comp_neg_eq_zero_of_re_fourier_eq_zero fun w => by
    obtain ⟨x, hx0, hx⟩ :=
      exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_masslessOrbitMeasure hm ht hℏ w
    exact (congrArg Complex.re (hx ψ)).trans (h x hx0)
  filter_upwards [h0] with p hp hp0
  simp only [hF, hp0, neg_eq_zero, ↓reduceDIte, norm_neg, Complex.real_smul, map_mul,
    Complex.conj_ofReal] at hp
  rw [← mul_add] at hp
  exact (mul_eq_zero.mp hp).resolve_left (by
    exact_mod_cast one_div_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hp0)))

/-- A real field built from plane waves on the positive-energy massless shell vanishes everywhere
only if its wave function vanishes almost everywhere. Here `ψ` is a spin-zero wave function on the
orbit of the null reference momentum `q`, with the invariant measure `d³p / (2 ‖p‖)` of
`Lorentz.Vector.masslessOrbitMeasure`. The four-momentum `k` runs over the orbit. The lemma needs
`ψ` and `‖k‖ * ‖ψ k‖` to be integrable, and a nonzero reduced Planck constant `ℏ`. -/
lemma ae_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ (masslessOrbitMeasure hm ht))
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖)
      (masslessOrbitMeasure hm ht))
    (h : ∀ x : SpaceTime 3, (planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) ψ x).re = 0) :
    ψ =ᵐ[masslessOrbitMeasure hm ht] 0 := by
  have h' (x : SpaceTime 3) : (planeWaveIntegral ℏ (masslessOrbitMeasure hm ht) (fun k =>
      -(Complex.I / ℏ) * (minkowskiMatrix (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0) *
        (k : Vector 3) (Sum.inl 0) : ℝ) * ψ k) x).re = 0 := by
    rw [← congrFun (deriv_re_planeWaveIntegral ℏ _ (Sum.inl 0) hψ hψ') x]
    simp only [h, SpaceTime.deriv_const, Pi.zero_apply]
  have h1 := ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero hm ht
    hℏ hψ fun x _ => h x
  have h2 := ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero hm ht
    hℏ (integrable_neg_I_div_mul_mul ℏ _ (Sum.inl 0) hψ hψ') fun x _ => h' x
  rw [Filter.EventuallyEq, Lorentz.Vector.ae_masslessOrbitMeasure_iff hm ht]
  filter_upwards [h1, h2] with p h1 h2 hp
  specialize h1 hp
  specialize h2 hp
  simp only [minkowskiMatrix.inl_0_inl_0, one_mul, ← Lorentz.Vector.timeComponent_eq_apply_inl_zero,
    Lorentz.Vector.timeComponent_masslessOrbitEquiv, norm_neg, map_mul, map_neg, map_div₀,
    Complex.conj_I, Complex.conj_ofReal] at h2
  have hr : -(Complex.I / ℏ) * (‖p‖ : ℂ) ≠ 0 := by
    have : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp
    simp [hℏ, this, Complex.I_ne_zero]
  have h3 : -(Complex.I / ℏ) * (‖p‖ : ℂ) * (2 * ψ (masslessOrbitEquiv hm ht ⟨p, hp⟩)) = 0 := by
    linear_combination h2 + (-(Complex.I / ℏ) * (‖p‖ : ℂ)) * h1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hr)).resolve_left two_ne_zero

end MasslessOrbit

/-!

## G. Real fields on the massive shell

The real part of the field also determines the wave function on the positive-energy mass shell.
The argument is the one for the massless shell. The time component of the four-momentum is now
`√(‖p‖ ^ 2 + ⟪q, q⟫ₘ)` instead of `‖p‖`, for spatial momentum `p`. Here `q` is the future
timelike reference momentum of the orbit. The time component is again the same at `p`
and at `-p`, and it never vanishes. A massive real field, such as the Proca field of a massive
vector particle, needs this.

-/

section MassiveOrbit

open Lorentz.Vector (massiveOrbitMeasure massiveOrbitEquiv)

variable {ℏ} (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

/-- Let `ψ` be an integrable wave function on the positive-energy mass shell, and let the reduced
Planck constant be nonzero. If the real part of its field vanishes at time zero, then for almost
every spatial momentum `p` the wave function at `p` is minus the complex conjugate of the wave
function at `-p`. -/
lemma ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero
    (hℏ : ℏ ≠ 0) {ψ : MulAction.orbit (restricted 3) q → ℂ}
    (hψ : Integrable ψ (massiveOrbitMeasure hm ht))
    (h : ∀ x : SpaceTime 3, x.timeComponent = 0 →
      (planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) ψ x).re = 0) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 3),
      ψ (massiveOrbitEquiv hm ht p) + starRingEnd ℂ (ψ (massiveOrbitEquiv hm ht (-p))) = 0 := by
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
    (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) • ψ (massiveOrbitEquiv hm ht p) with hF
  have hFi : Integrable F := (Lorentz.Vector.integrable_massiveOrbitMeasure_iff hm ht).1 hψ
  have h0 := hFi.ae_add_conj_comp_neg_eq_zero_of_re_fourier_eq_zero fun w => by
    obtain ⟨x, hx0, hx⟩ :=
      exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_massiveOrbitMeasure hm ht hℏ w
    exact (congrArg Complex.re (hx ψ)).trans (h x hx0)
  filter_upwards [h0] with p hp
  simp only [hF, norm_neg, Complex.real_smul, map_mul, Complex.conj_ofReal] at hp
  rw [← mul_add] at hp
  have hp0 : 0 < 2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := by positivity
  exact (mul_eq_zero.mp hp).resolve_left (by exact_mod_cast (one_div_pos.2 hp0).ne')

/-- A real field built from plane waves on the positive-energy mass shell vanishes everywhere only
if its wave function vanishes almost everywhere. Here `ψ` is a spin-zero wave function on the
orbit of the future timelike reference momentum `q`, with the invariant measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`. The four-momentum `k` runs over the orbit. The lemma needs
`ψ` and `‖k‖ * ‖ψ k‖` to be integrable, and a nonzero reduced Planck constant `ℏ`. -/
lemma ae_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : Integrable ψ (massiveOrbitMeasure hm ht))
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖)
      (massiveOrbitMeasure hm ht))
    (h : ∀ x : SpaceTime 3, (planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) ψ x).re = 0) :
    ψ =ᵐ[massiveOrbitMeasure hm ht] 0 := by
  have h' (x : SpaceTime 3) : (planeWaveIntegral ℏ (massiveOrbitMeasure hm ht) (fun k =>
      -(Complex.I / ℏ) * (minkowskiMatrix (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0) *
        (k : Vector 3) (Sum.inl 0) : ℝ) * ψ k) x).re = 0 := by
    rw [← congrFun (deriv_re_planeWaveIntegral ℏ _ (Sum.inl 0) hψ hψ') x]
    simp only [h, SpaceTime.deriv_const, Pi.zero_apply]
  have h1 := ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero hm ht
    hℏ hψ fun x _ => h x
  have h2 := ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero hm ht
    hℏ (integrable_neg_I_div_mul_mul ℏ _ (Sum.inl 0) hψ hψ') fun x _ => h' x
  rw [Filter.EventuallyEq, Lorentz.Vector.ae_massiveOrbitMeasure_iff hm ht]
  filter_upwards [h1, h2] with p h1 h2
  simp only [minkowskiMatrix.inl_0_inl_0, one_mul, ← Lorentz.Vector.timeComponent_eq_apply_inl_zero,
    Lorentz.Vector.timeComponent_massiveOrbitEquiv, norm_neg, map_mul, map_neg, map_div₀,
    Complex.conj_I, Complex.conj_ofReal] at h2
  have hr : -(Complex.I / ℏ) * (√(‖p‖ ^ 2 + ⟪q, q⟫ₘ) : ℂ) ≠ 0 := by
    have : (√(‖p‖ ^ 2 + ⟪q, q⟫ₘ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
    simp [hℏ, this, Complex.I_ne_zero]
  have h3 : -(Complex.I / ℏ) * (√(‖p‖ ^ 2 + ⟪q, q⟫ₘ) : ℂ) *
      (2 * ψ (massiveOrbitEquiv hm ht p)) = 0 := by
    linear_combination h2 + (-(Complex.I / ℏ) * (√(‖p‖ ^ 2 + ⟪q, q⟫ₘ) : ℂ)) * h1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hr)).resolve_left two_ne_zero

end MassiveOrbit

/-!

## H. States of bounded energy

-/

section BoundedEnergy

open scoped ContDiff

variable {ν}

/-- Cut a square-integrable spin-zero wave function `ψ` off at time component `r`, a real bound.
Its field is smooth. The orbit lies in the causal future of the origin. The measure `ν` gives
finite measure to the four-momenta below the cut-off. -/
lemma contDiff_planeWaveIntegral_indicator_timeComponent_le (hq : Vector.causallyFollows 0 q)
    {r : ℝ} (hν : ν {k | (k : Vector 3).timeComponent ≤ r} ≠ ⊤)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : MemLp ψ 2 ν) :
    ContDiff ℝ ∞ (planeWaveIntegral ℏ ν
      ({k : MulAction.orbit (restricted 3) q | (k : Vector 3).timeComponent ≤ r}.indicator ψ)) :=
  contDiff_planeWaveIntegral ℏ ν fun n _ =>
    Vector.integrable_pow_mul_norm_indicator_timeComponent_le hq hν hψ n

/-- Cut a square-integrable spin-zero wave function `ψ` off at time component `r`, a real bound.
Its field solves the Klein–Gordon equation with the mass term `⟪q, q⟫ₘ / ℏ²`. Here `q` is the
reference momentum of the orbit. The orbit lies in the causal future of the origin. `ℏ` is the
reduced Planck constant. The measure `ν` gives finite measure to the four-momenta below the
cut-off. -/
lemma dAlembertian_planeWaveIntegral_indicator_timeComponent_le
    (hq : Vector.causallyFollows 0 q) {r : ℝ} (hν : ν {k | (k : Vector 3).timeComponent ≤ r} ≠ ⊤)
    {ψ : MulAction.orbit (restricted 3) q → ℂ} (hψ : MemLp ψ 2 ν) :
    SpaceTime.dAlembertian (planeWaveIntegral ℏ ν
      ({k : MulAction.orbit (restricted 3) q | (k : Vector 3).timeComponent ≤ r}.indicator ψ)) =
      (-(⟪q, q⟫ₘ / ℏ ^ 2)) • planeWaveIntegral ℏ ν
        ({k : MulAction.orbit (restricted 3) q | (k : Vector 3).timeComponent ≤ r}.indicator ψ) :=
  dAlembertian_planeWaveIntegral ℏ ν (Vector.integrable_indicator_timeComponent_le hν hψ)
    (Vector.integrable_pow_mul_norm_indicator_timeComponent_le hq hν hψ 2)

/-- The states whose fields are smooth solutions of the Klein–Gordon equation are dense in the
one-particle Hilbert space `Lp ℂ 2 ν` of a spin-zero particle. The mass term is `⟪q, q⟫ₘ / ℏ²`.
Here `q` is the reference momentum of the orbit. The orbit lies in the causal future of the
origin. `ℏ` is the reduced Planck constant. For every real bound `r`, the measure `ν` gives finite
measure to the four-momenta with time component at most `r`. -/
lemma dense_contDiff_and_dAlembertian_planeWaveIntegral_eq_smul
    (hq : Vector.causallyFollows 0 q)
    (hν : ∀ r : ℝ, ν {k | (k : Vector 3).timeComponent ≤ r} ≠ ⊤) :
    Dense {f : Lp ℂ 2 ν | ContDiff ℝ ∞ (planeWaveIntegral ℏ ν f) ∧
      SpaceTime.dAlembertian (planeWaveIntegral ℏ ν f) =
        (-(⟪q, q⟫ₘ / ℏ ^ 2)) • planeWaveIntegral ℏ ν f} := by
  refine (Vector.dense_setOf_forall_integrable_pow_mul_norm (E := ℂ) hq hν).mono fun f hf => ?_
  exact ⟨contDiff_planeWaveIntegral ℏ ν fun n _ => hf n, dAlembertian_planeWaveIntegral ℏ ν
    ((integrable_norm_iff (Lp.aestronglyMeasurable f)).1 (by simpa using hf 0)) (hf 2)⟩

/-- The states of a massive spin-zero particle whose fields are smooth solutions of the
Klein–Gordon equation are dense in its one-particle Hilbert space. The orbit is that of the future
timelike reference momentum `q`. The measure is the invariant measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`. The mass term is `⟪q, q⟫ₘ / ℏ²`. Here `ℏ` is the reduced
Planck constant. -/
lemma dense_contDiff_and_dAlembertian_planeWaveIntegral_massiveOrbitMeasure_eq_smul
    (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent) :
    Dense {f : Lp ℂ 2 (Vector.massiveOrbitMeasure hm ht) |
      ContDiff ℝ ∞ (planeWaveIntegral ℏ (Vector.massiveOrbitMeasure hm ht) f) ∧
      SpaceTime.dAlembertian (planeWaveIntegral ℏ (Vector.massiveOrbitMeasure hm ht) f) =
        (-(⟪q, q⟫ₘ / ℏ ^ 2)) • planeWaveIntegral ℏ (Vector.massiveOrbitMeasure hm ht) f} :=
  dense_contDiff_and_dAlembertian_planeWaveIntegral_eq_smul ℏ
    (Vector.causallyFollows_zero_iff.2 ⟨hm.le, ht.le⟩)
    fun r => (Vector.massiveOrbitMeasure_setOf_timeComponent_le_lt_top hm ht r).ne

/-- The states of a massless spin-zero particle whose fields are smooth solutions of the wave
equation are dense in its one-particle Hilbert space. The orbit is that of the future null
reference momentum `q`. The measure is the invariant measure `d³p / (2 ‖p‖)` of
`Lorentz.Vector.masslessOrbitMeasure`. Here `ℏ` is the reduced Planck constant. -/
lemma dense_contDiff_and_dAlembertian_planeWaveIntegral_masslessOrbitMeasure_eq_zero
    (hm : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent) :
    Dense {f : Lp ℂ 2 (Vector.masslessOrbitMeasure hm ht) |
      ContDiff ℝ ∞ (planeWaveIntegral ℏ (Vector.masslessOrbitMeasure hm ht) f) ∧
      SpaceTime.dAlembertian (planeWaveIntegral ℏ (Vector.masslessOrbitMeasure hm ht) f) = 0} := by
  refine (dense_contDiff_and_dAlembertian_planeWaveIntegral_eq_smul ℏ
    (Vector.causallyFollows_zero_iff.2 ⟨hm.ge, ht.le⟩)
    fun r => (Vector.masslessOrbitMeasure_setOf_timeComponent_le_lt_top hm ht r).ne).mono ?_
  rintro f ⟨hf, hf'⟩
  refine ⟨hf, ?_⟩
  rw [hf', hm, zero_div, neg_zero, zero_smul]

end BoundedEnergy

/-!

## I. Momentum reversal

-/

/-- Reversing the momenta of a spin-zero wave function `ψ` reflects its field in space, when the
measure `ν` on the orbit is kept by momentum reversal. -/
lemma planeWaveIntegral_momentumReversal
    (hν : MeasurePreserving (Vector.momentumReversal q) ν ν)
    (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ ν (fun k => ψ (Vector.momentumReversal q k)) x =
      planeWaveIntegral ℏ ν ψ ((parity : LorentzGroup 3) • x) := by
  rw [planeWaveIntegral_def, planeWaveIntegral_def]
  refine (integral_congr_ae (ae_of_all _ fun k => ?_)).trans (hν.integral_comp'
    fun k => ψ k * SpaceTime.planeWave ℏ k ((parity : LorentzGroup 3) • x))
  rw [Vector.coe_momentumReversal_apply, SpaceTime.planeWave_lorentzGroup_smul]

/-- Reversing the momenta of a spin-zero wave function `ψ` and taking its complex conjugate
conjugates its field and reverses it in time, when the measure `ν` on the orbit is kept by momentum
reversal. -/
lemma planeWaveIntegral_star_momentumReversal
    (hν : MeasurePreserving (Vector.momentumReversal q) ν ν)
    (ψ : MulAction.orbit (restricted 3) q → ℂ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ ν (fun k => starRingEnd ℂ (ψ (Vector.momentumReversal q k))) x =
      starRingEnd ℂ (planeWaveIntegral ℏ ν ψ (-((parity : LorentzGroup 3) • x))) := by
  rw [← smul_neg, ← planeWaveIntegral_momentumReversal ℏ ν hν, planeWaveIntegral_def,
    planeWaveIntegral_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  rw [map_mul, SpaceTime.planeWave_apply_neg, Complex.conj_conj]

end Lorentz.ISL2C
