/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.DiracOperator
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.HelicityEquiv
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.SpinOneHalfEquiv
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinOneHalf
public import PhyslibFrontier.Relativity.Poincare.PlaneWaveIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
/-!

# The plane-wave integral of a spin-1/2 wave function

## i. Overview

A one-particle state of a free spin-1/2 particle is a wave function `ψ` on an orbit of
four-momenta. Its value at each momentum `k` is a spin state in
`Fermion.Dirac.momentumSpaceSolutions c m q`. These are the Dirac solutions at the reference
momentum `q`, with mass `m` and speed of light `c`. The standard Lorentz transformation `L k`
carries the spin state to the spinor amplitude `rep (L k) (ψ k)` of the plane wave of `k`. Here
`ℏ` is the reduced Planck constant. The field superposes these plane waves with a measure `ν` on
the orbit:

`∫ SpaceTime.planeWave ℏ k x • rep (L k) (ψ k) dν(k)` at the event `x`.

On the positive-energy mass shell with the measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`, this is the usual expansion of a positive-energy Dirac
field with the spinors `u(p)`. It is the integral version of `Fermion.Dirac.planeWaveExpansion`,
and the spin-1/2 analogue of `Lorentz.ISL2C.planeWaveIntegral`.

Physlib's Dirac spinors carry no topology. So the integral is taken in the chiral components
`Fermion.Dirac.chiralBasis`, as the derivatives in the Dirac operator are. Each chiral component
of the field is a spin-zero plane-wave integral. The integral is zero by convention if the
amplitudes are not integrable. Lorentz transformations act on the chiral components through
`Fermion.Dirac.repCoordCLE`, and the gamma matrices through `Fermion.Dirac.gammaCoordCLM`.

We prove that the field

- is linear in the wave function: the superposition principle;
- is a Dirac spinor field: after transforming the wave function by a Poincaré transformation `g`,
  the field at `x` is `rep g.lorentz` applied to the old field at `g⁻¹ • x`, for an invariant `ν`;
- solves the Dirac equation: `Fermion.Dirac.diracOperator ℏ` sends it to `m * c.val` times itself;
- has chiral components that solve the Klein–Gordon equation with the mass term `⟪q, q⟫ₘ / ℏ²`;
- determines the wave function up to a set of measure zero, on the positive-energy mass shell
  with the measure `d³p / (2 p⁰)`. This needs the chiral components of the wave function's
  spinor amplitudes to be integrable. The values of the field at time zero already determine it.
  Each chiral component of the field is a spin-zero plane-wave integral, and
  `Lorentz.ISL2C.ae_eq_zero_of_planeWaveIntegral_eq_zero` applies to it. The same holds on the
  positive-energy massless shell with the measure `d³p / (2 ‖p‖)`, where `p` is the spatial
  momentum.

The derivatives need the amplitudes to fall off at large momenta. We ask that their chiral
components, and `‖k‖` times their norm, are integrable, with `‖k‖` the Euclidean norm of the
four-momentum. For the Klein–Gordon equation we ask the same with `‖k‖ ^ 2`.

The spin states can also be taken in an equivalent spin space, through
`Lorentz.ISL2C.inducedRepresentationCongr`. For a massive particle of spin one-half they are in
`ℂ²`, and `Fermion.Dirac.spinOneHalfEquiv` sends a Dirac solution at rest `(ξ, ξ)` to `ξ`. The
states of the one-particle Hilbert space `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf`
are square-integrable wave functions with values in `ℂ²`, for the invariant measure
`d³p / (2 p⁰)`. Every state gives a plane-wave integral, which does not depend on the choice of
wave function of the state. Poincaré transformations of the state act on it as on a Dirac
spinor field. The Dirac equation holds for the wave functions whose spinor amplitudes satisfy
the integrability conditions above. A square-integrable wave function need not satisfy them, so
not every state is covered.

For a massless particle the chirality `γ⁵`, written `gamma5`, acts on the field through the spin
states, for every wave function. With the reference momentum along the z axis, the equivalence
`Fermion.Dirac.helicityEquiv` describes a massless solution by its two helicity amplitudes. A wave
function of helicity `-1 / 2` alone gives a left-handed field, with `γ⁵` equal to `-1`. A wave
function of helicity `1 / 2` alone gives a right-handed field.

## ii. Key results

- `Fermion.Dirac.planeWaveIntegral` : the plane-wave integral of a spin-1/2 wave function.
- `Fermion.Dirac.chiralBasis_equivFun_planeWaveIntegral_apply` : its chiral components are
  spin-zero plane-wave integrals.
- `Fermion.Dirac.planeWaveIntegral_add` : the superposition principle.
- `Fermion.Dirac.planeWaveIntegral_inducedRepresentation` : it transforms as a Dirac spinor field.
- `Fermion.Dirac.deriv_planeWaveIntegral` : its derivatives.
- `Fermion.Dirac.diracOperator_planeWaveIntegral` : it solves the Dirac equation.
- `Fermion.Dirac.dAlembertian_planeWaveIntegral` : its chiral components solve the Klein–Gordon
  equation.
- `Fermion.Dirac.planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation` : wave
  functions in an equivalent spin space, such as `ℂ²`, give Dirac spinor fields.
- `Fermion.Dirac.planeWaveIntegral_inducedUnitaryRepresentationSpinOneHalf` : the states of the
  massive spin one-half Hilbert space give Dirac spinor fields.
- `Fermion.Dirac.diracOperator_planeWaveIntegral_inducedRepresentationCongr` : the integral of a
  wave function in an equivalent spin space solves the Dirac equation.
- `Fermion.Dirac.gamma5_planeWaveIntegral` : for a massless particle, the chirality of the field
  is that of its spin states.
- `Fermion.Dirac.gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm_eq_neg` :
  a massless wave function of helicity `-1 / 2` gives a left-handed field.
- `Fermion.Dirac.gamma5_planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm_eq_self` :
  a massless wave function of helicity `1 / 2` gives a right-handed field.
- `Fermion.Dirac.ae_eq_zero_of_planeWaveIntegral_eq_zero` : on the positive-energy mass shell, a
  field that vanishes at time zero comes from a wave function that vanishes almost everywhere,
  when the chiral components of its spinor amplitudes are integrable.
- `Fermion.Dirac.planeWaveIntegral_inj` : on the positive-energy mass shell, the field determines
  the wave function, when the chiral components of the spinor amplitudes are integrable.
- `Fermion.Dirac.planeWaveIntegral_masslessOrbitMeasure_inj` : the same on the positive-energy
  massless shell.

## iii. Table of contents

- A. The plane-wave integral
- B. Poincaré covariance
- C. Derivatives, the Dirac and Klein–Gordon equations
- D. Wave functions in an equivalent spin space
- E. Massless fields: chirality and helicity
- F. The field determines the wave function

## iv. References

* Wikipedia, Dirac equation, section Plane wave solutions, for the plane-wave solutions, their
  superpositions, and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>.
  [ref: wikipedia_dirac_equation]
* Steane, An introduction to spinors, section VI.A, for reading the Dirac equation in momentum
  space as an equation for plane waves. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>.
  [ref: steane2013_spinors]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.5, for the expansion
  of the Dirac field as an integral over momenta of plane waves with the spinors `u(p)`.
  [ref: peskin_schroeder_qft]
* Wikipedia, Weyl equation, subsection Helicity, for the left-handed massless spinor having
  helicity `-1 / 2` and the right-handed one `1 / 2`.
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]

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

/-- The plane-wave integral of the spin-1/2 wave function `ψ` on the momentum orbit of the
reference momentum `q`. Here `ℏ` is the reduced Planck constant and `ν` is a measure on the
orbit. Let `k` be a four-momentum on the orbit. The standard Lorentz transformation `L k` carries
the spin state `ψ k` to the Dirac spinor `rep (L k) (ψ k)`. At the event `x` the field is the
superposition
`∫ SpaceTime.planeWave ℏ k x • rep (L k) (ψ k) dν(k)`. Dirac spinors carry no topology, so the
integral is taken in the chiral components `chiralBasis.equivFun`. It is zero by convention if
these components are not integrable. -/
def planeWaveIntegral (ℏ : ℝ) (L : Lorentz.ISL2C.StandardLorentzTransformation q)
    (ν : Measure (MulAction.orbit (restricted 3) q))
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    Dirac :=
  chiralBasis.equivFun.symm
    (∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν)

variable (ℏ : ℝ) (L : Lorentz.ISL2C.StandardLorentzTransformation q)
  (ν : Measure (MulAction.orbit (restricted 3) q))

/-- The plane-wave integral is the integral of the plane waves times the spinor amplitudes, taken
in the chiral components. The amplitude at the four-momentum `k` on the orbit is
`rep (L k) (ψ k)`. Here `ψ` is the spin-1/2 wave function and `L k` the standard Lorentz
transformation at `k`. -/
lemma planeWaveIntegral_def (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q)
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν ψ x = chiralBasis.equivFun.symm
      (∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν) := rfl

/-- The chiral components of the plane-wave integral at the event `x` are the integral of the
plane waves times the chiral components of the spinor amplitudes `rep (L k) (ψ k)`. Here `k` is
the four-momentum on the orbit, `ψ` the spin-1/2 wave function and `L k` the standard Lorentz
transformation at `k`. -/
lemma chiralBasis_equivFun_planeWaveIntegral
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) (x : SpaceTime 3) :
    chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ x) =
      ∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν := by
  rw [planeWaveIntegral_def, LinearEquiv.apply_symm_apply]

/-- Let `ψ` be a spin-1/2 wave function and `k` the four-momentum on the orbit. The standard
Lorentz transformation `L k` gives the spinor amplitude `rep (L k) (ψ k)`. If the chiral
components of these amplitudes are integrable, so are these components times the plane waves at
the event `x`. Plane waves are pure phases, so they do not change the size of the amplitudes. -/
lemma integrable_planeWave_smul
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν) (x : SpaceTime 3) :
    Integrable (fun k : MulAction.orbit (restricted 3) q =>
      SpaceTime.planeWave ℏ k x • chiralBasis.equivFun (rep (L k) (ψ k))) ν :=
  hψ.norm.mono' (((SpaceTime.continuous_planeWave_momentum ℏ x).comp
      continuous_subtypeVal).aestronglyMeasurable.smul hψ.aestronglyMeasurable)
    (ae_of_all _ fun k => by rw [norm_smul, SpaceTime.norm_planeWave, one_mul])

/-- Each chiral component of the plane-wave integral is a spin-zero plane-wave integral. Let `ψ`
be the spin-1/2 wave function and `k` the four-momentum on the orbit. The standard Lorentz
transformation `L k` gives the spinor amplitude `rep (L k) (ψ k)`. At the event `x` the component
`i` of the field is `Lorentz.ISL2C.planeWaveIntegral` of the component `i` of these amplitudes.
This needs the chiral components of the amplitudes to be integrable. -/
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

/-- The chiral components of the plane-wave integral, as functions on spacetime, are spin-zero
plane-wave integrals. Let `ψ` be the spin-1/2 wave function and `k` the four-momentum on the
orbit. The standard Lorentz transformation `L k` gives the spinor amplitude `rep (L k) (ψ k)`.
The spin-zero wave functions are the chiral components of these amplitudes. This needs the
chiral components of the amplitudes to be integrable. -/
lemma chiralBasis_equivFun_comp_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν) :
    (fun y => chiralBasis.equivFun (planeWaveIntegral ℏ L ν ψ y)) =
      fun y i => Lorentz.ISL2C.planeWaveIntegral ℏ ν
        (fun k : MulAction.orbit (restricted 3) q => chiralBasis.equivFun (rep (L k) (ψ k)) i) y :=
  funext fun y => funext fun i => chiralBasis_equivFun_planeWaveIntegral_apply ℏ L ν hψ y i

/-- The superposition principle: the plane-wave integral of the sum of two spin-1/2 wave
functions `ψ` and `φ` is the sum of their plane-wave integrals. At the four-momentum `k` on the
orbit, the spinor amplitude of `ψ` is `rep (L k) (ψ k)`, with `L k` the standard Lorentz
transformation at `k`. The chiral components of the spinor amplitudes of both wave functions must
be integrable. -/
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

/-- Multiplying the spin-1/2 wave function by the complex number `a` multiplies its plane-wave
integral by `a`. -/
lemma planeWaveIntegral_smul (a : ℂ)
    (ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q) :
    planeWaveIntegral ℏ L ν (a • ψ) = a • planeWaveIntegral ℏ L ν ψ := by
  funext x
  simp only [planeWaveIntegral_def, Pi.smul_apply, Submodule.coe_smul, map_smul]
  rw [← map_smul, ← integral_smul]
  congr 2
  funext k
  exact smul_comm _ _ _

/-- The plane-wave integral of the difference of two spin-1/2 wave functions `ψ` and `φ` is the
difference of their plane-wave integrals. At the four-momentum `k` on the orbit, the spinor
amplitude of `ψ` is `rep (L k) (ψ k)`, with `L k` the standard Lorentz transformation at `k`. The
chiral components of the spinor amplitudes of both wave functions must be integrable. -/
lemma planeWaveIntegral_sub
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) ν)
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) ν) :
    planeWaveIntegral ℏ L ν (ψ - φ) = planeWaveIntegral ℏ L ν ψ - planeWaveIntegral ℏ L ν φ := by
  have hφ' : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (((-1 : ℂ) • φ) k))) ν := by
    refine (hφ.smul (-1 : ℂ)).congr (ae_of_all _ fun k => ?_)
    simp
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ, planeWaveIntegral_add ℏ L ν hψ hφ',
    planeWaveIntegral_smul, neg_one_smul, sub_eq_add_neg]

/-!

## B. Poincaré covariance

-/

/-- The plane-wave integral is a Dirac spinor field. Transform the spin-1/2 wave function `ψ` by
the Poincaré transformation `g`, through the induced representation with the spin representation
`littleGroupRep c m q`. Here `q` is the reference momentum, `m` the mass and `c` the speed of
light. The plane-wave integral of the transformed wave function at the event `x` is
`rep g.lorentz` applied to the old one at the event `g⁻¹ • x`, which `g` moves to `x`. This holds
for every wave function. The measure `ν` must be Lorentz invariant, so that relabelling the
momenta does not change the integral. The translation phase of each momentum is absorbed into
its plane wave. The Wigner element, followed by the standard Lorentz transformation at the new
momentum, is the standard Lorentz transformation at the old momentum followed by `g.lorentz`. -/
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

/-- Let `ψ` be a spin-1/2 wave function and `k` the four-momentum on the orbit, with Euclidean
norm `‖k‖`. The standard Lorentz transformation `L k` gives the spinor amplitude
`rep (L k) (ψ k)`. Suppose the chiral components of these amplitudes are integrable, and so is
`‖k‖` times their norm. Multiply `ψ` by `-I/ℏ` times the covariant component
`minkowskiMatrix μ μ * k μ` of the four-momentum. Here `I` is the imaginary unit and `ℏ` the
reduced Planck constant. Then the chiral components of the new spinor
amplitudes are integrable too. This is the wave function of the derivative along the coordinate
`μ`, by `deriv_planeWaveIntegral`. -/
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

/-- The derivative of the chiral components of the plane-wave integral along the coordinate `μ`
is again a plane-wave integral. The spin-1/2 wave function `ψ` is multiplied by `-I/ℏ` times the
covariant component `minkowskiMatrix μ μ * k μ` of the four-momentum `k` on the orbit. Here `I` is
the imaginary unit and `ℏ` the reduced Planck constant. So the momentum operator `I ℏ ∂_μ` acts
on the field by multiplying the wave function by the covariant momentum. The standard Lorentz
transformation `L k` gives the spinor amplitude `rep (L k) (ψ k)`. This needs the chiral
components of these amplitudes to be integrable, and `‖k‖` times their norm too, with `‖k‖` the
Euclidean norm. It follows from the spin-zero `Lorentz.ISL2C.deriv_planeWaveIntegral`
in each chiral component. -/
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

/-- The plane-wave integral solves the Dirac equation. With the mass `m` and the speed of light
`c`, the Dirac operator sends the field to `m * c.val` times the field. Let `ψ` be the spin-1/2
wave function and `k` the four-momentum on the orbit. The standard Lorentz transformation `L k`
gives the spinor amplitude `rep (L k) (ψ k)`. It solves the Dirac equation in momentum space at
`k`, by `rep_apply_mem_momentumSpaceSolutions_of_smul_eq`. Under the integral sign, the Dirac
operator replaces it by `k̸` applied to it, where `k̸` is the slash `gammaMatrix k`. This is
`I_mul_smul_sum_smul_gamma_apply`. This needs the chiral components of the spinor amplitudes to be
integrable, and `‖k‖` times their norm too, where `‖k‖` is the Euclidean norm of
the four-momentum. The reduced Planck constant `ℏ` must be nonzero. -/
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

/-- The chiral components of the plane-wave integral solve the Klein–Gordon equation. The
d'Alembertian sends them to `-⟪q, q⟫ₘ / ℏ²` times themselves. Here `q` is the reference
momentum and `ℏ` the reduced Planck constant. Every momentum on the orbit of `q` has the same
square `⟪q, q⟫ₘ`. On a mass shell it is the square of the product of the mass and the speed of
light. Let `ψ` be the spin-1/2 wave function and `k` the four-momentum on the orbit. The standard
Lorentz transformation `L k` gives the spinor amplitude `rep (L k) (ψ k)`. This needs the chiral
components of these amplitudes to be integrable, and `‖k‖ ^ 2` times their norm too, where `‖k‖`
is the Euclidean norm of `k`. Each chiral component is a spin-zero plane-wave integral, so this
follows from the spin-zero `Lorentz.ISL2C.dAlembertian_planeWaveIntegral`. -/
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

/-!

## D. Wave functions in an equivalent spin space

-/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V}

/-- The plane-wave integral of a wave function in an equivalent spin space is a Dirac spinor
field. Here `m` is the mass and `c` the speed of light. The reference momentum is `q`. Here `D` is
a spin representation on the space `V`, and `e` is an equivalence of `D` with the spin
representation `littleGroupRep c m q` on the Dirac solutions. Here `ℏ` is the reduced Planck
constant. The standard Lorentz transformation `L k` carries `q` to the momentum `k` of the orbit.
The map `Lorentz.ISL2C.inducedRepresentationCongr ℏ L e` turns a wave function `ψ` with values in
`V` into one with values in the Dirac solutions. Transform `ψ` by the Poincaré transformation `g`,
through the induced representation of `D`. The plane-wave integral at the event `x` is then
`rep g.lorentz` applied to the old one at the event `g⁻¹ • x`. The measure `ν` on the orbit must
be Lorentz invariant. For spin one-half, `D` can be the representation
`Lorentz.Vector.spinOneHalfRepresentation` on `ℂ²` and `e` the inverse of `spinOneHalfEquiv`. -/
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

/-- The plane-wave integral of a state of a one-particle Hilbert space is a Dirac spinor field.
The Hilbert space is `Lorentz.ISL2C.inducedUnitaryRepresentation`. Its states are the
square-integrable wave functions on the orbit, for the Lorentz-invariant measure `ν`. Their spin
states lie in a Hilbert space `H`, with a continuous unitary spin representation `D`. The standard
Lorentz transformation `L k` carries the reference momentum `q` to the momentum `k` of the orbit.
Its matrix depends measurably on `k`. Here `m` is the mass and `c` the speed of light. Here `e` is
an equivalence of `D` with the spin representation `littleGroupRep c m q` on the Dirac solutions.
Through `e`, the wave function `⇑f` of any state `f` gives a plane-wave integral. Transform `f`
by the Poincaré transformation `g`. The plane-wave integral at the event `x` is then `rep g.lorentz`
applied to the old one at the event `g⁻¹ • x`. The integral does not depend on which wave function
of the state is used, since two of them differ only on a set of measure zero. -/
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
  rw [← planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation, planeWaveIntegral_def,
    planeWaveIntegral_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lorentz.ISL2C.coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' ν g f]
    with k hk
  rw [Lorentz.ISL2C.inducedRepresentationCongr_apply,
    Lorentz.ISL2C.inducedRepresentationCongr_apply, hk]

open Lorentz.Vector (restMomentum) in
/-- The plane-wave integral of a wave function `ψ` of spin states in `ℂ²`. Here `m` is the
nonzero mass and `c` the speed of light. The inverse of `spinOneHalfEquiv` sends the spin state
`ψ k` at each momentum `k` to the Dirac spinor `(ψ k, ψ k)` at rest, by
`coe_spinOneHalfEquiv_symm_apply`. The standard Lorentz transformation `L k` carries it to `k`.
There it is the amplitude of the plane wave of `k`. -/
lemma planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm (hm : m ≠ 0)
    (L : Lorentz.ISL2C.StandardLorentzTransformation (restMomentum c m : Lorentz.Vector))
    (ν : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector)))
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector) →
      EuclideanSpace ℂ (Fin 2))
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (spinOneHalfEquiv c hm).symm ψ) x =
      chiralBasis.equivFun.symm (∫ k, SpaceTime.planeWave ℏ k x •
        chiralBasis.equivFun (rep (L k) ⟨⟨(ψ k).ofLp⟩, ⟨(ψ k).ofLp⟩⟩) ∂ν) := rfl

section SpinOneHalf

open Lorentz.Vector (restMomentum massiveOrbitMeasure minkowskiProduct_self_eq_of_mem_massShell
  restMomentum_mem_massShell timeComponent_pos_of_mem_massShell)

variable (hm : 0 < m)

/-- The Lorentz-invariant measure `d³p / (2 p⁰)` on the positive-energy mass shell of the positive
mass `m`, as in `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf`. -/
local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The plane-wave integral of a state of a massive particle of spin one-half is a Dirac spinor
field. The states form the one-particle Hilbert space
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf`, with spin states in `ℂ²`. Here `m` is the
positive mass and `c` the speed of light. Let `f` be a state, with wave function `⇑f`. The
inverse of `spinOneHalfEquiv` turns `⇑f` into a wave function of Dirac solutions at rest. The
standard boosts `Lorentz.ISL2C.standardBoost` carry them to each momentum, and the measure is
`d³p / (2 p⁰)`. Transform `f` by the Poincaré transformation `g`. The plane-wave integral at
the event `x` is then `rep g.lorentz` applied to the old one at the event `g⁻¹ • x`. -/
lemma planeWaveIntegral_inducedUnitaryRepresentationSpinOneHalf (g : Lorentz.ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) μₘ
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm
          ⇑(Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f)) x =
      rep g.lorentz (planeWaveIntegral ℏ (Lorentz.ISL2C.standardBoost c hm) μₘ
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ (Lorentz.ISL2C.standardBoost c hm)
          (spinOneHalfEquiv c hm.ne').symm ⇑f) (g⁻¹ • x)) :=
  planeWaveIntegral_inducedRepresentationCongr_inducedUnitaryRepresentation ℏ _ _ _ _ _ _ g f x

end SpinOneHalf

variable {ℏ}

/-- The plane-wave integral of a wave function in an equivalent spin space solves the Dirac
equation. Here `m` is the mass and `c` the speed of light. The reference momentum is `q`. Here
`e` is an equivalence of the spin representation `D` with `littleGroupRep c m q`. The Dirac
operator sends the field to `m * c.val` times the field. Let `ψ` be the wave function and `k` the
four-momentum on the orbit. The standard Lorentz transformation `L k` gives the spinor amplitude
`rep (L k) (e (ψ k))`. Its chiral components must be integrable. So must `‖k‖` times their norm,
where `‖k‖` is the Euclidean norm of `k`. The reduced Planck constant `ℏ` must be nonzero. -/
lemma diracOperator_planeWaveIntegral_inducedRepresentationCongr (hℏ : ℏ ≠ 0)
    (e : D.Equiv (littleGroupRep c m q)) {ψ : MulAction.orbit (restricted 3) q → V}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (e (ψ k)))) ν)
    (hψ' : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      ‖(k : Lorentz.Vector)‖ * ‖chiralBasis.equivFun (rep (L k) (e (ψ k)))‖) ν) :
    diracOperator ℏ (planeWaveIntegral ℏ L ν (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ)) =
      ((m * c.val : ℝ) : ℂ) •
        planeWaveIntegral ℏ L ν (Lorentz.ISL2C.inducedRepresentationCongr ℏ L e ψ) :=
  diracOperator_planeWaveIntegral L ν hℏ hψ hψ'

/-!

## E. Massless fields: chirality and helicity

-/

variable (ℏ)

/-- For a massless particle, the chirality `γ⁵`, written `gamma5`, of the field is that of its spin
states. Here `ψ` is a wave function with values in the massless solutions at the reference
momentum `q`. The chirality maps these solutions to massless solutions. Applied to the plane-wave
integral at the event `x`, it gives the integral of the wave function whose spin states are
multiplied by `γ⁵`. This holds for every wave function and every measure `ν`. The standard Lorentz
transformation `L k` carries `q` to the momentum `k` of the orbit. It acts on Dirac spinors by
`rep (L k)`, which commutes with `γ⁵`. -/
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
/-- The plane-wave integral of a massless wave function `ψ` given by its two helicity amplitudes.
Here `E` is the nonzero energy of the reference momentum along the z axis, and `c` the speed of
light. The inverse of `helicityEquiv` sends the amplitudes `ψ k` at each momentum `k` to the
massless solution along the z axis with these amplitudes. The standard Lorentz transformation
`L k` carries it to `k`. There it is the amplitude of the plane wave of `k`. -/
lemma planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm (hE : E ≠ 0)
    (L : Lorentz.ISL2C.StandardLorentzTransformation (masslessMomentum c E 2))
    (ν : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E 2)))
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E 2) → ℂ × ℂ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ν
        (Lorentz.ISL2C.inducedRepresentationCongr ℏ L (helicityEquiv c hE).symm ψ) x =
      chiralBasis.equivFun.symm (∫ k, SpaceTime.planeWave ℏ k x • chiralBasis.equivFun
        (rep (L k) ⟨(ψ k).1 • LeftHandedWeyl.basis 1, (ψ k).2 • DualRightHandedWeyl.basis 0⟩) ∂ν) :=
  rfl

open Lorentz.Vector (masslessMomentum) in
/-- The chirality `γ⁵`, written `gamma5`, of the field of a massless wave function `ψ` given by its
two helicity amplitudes. Here `E` is the nonzero energy of the reference momentum along the z
axis, and `c` the speed of light. The chirality changes the sign of the amplitude of helicity
`-1 / 2` at every momentum. It keeps the amplitude of helicity `1 / 2`. -/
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
/-- A massless wave function `ψ` of helicity `-1 / 2` gives a left-handed field. Its amplitude of
helicity `1 / 2` is zero at every momentum. The chirality `γ⁵`, written `gamma5`, then multiplies
the field by `-1` at every event `x`. Here `E` is the nonzero energy of the reference momentum
along the z axis, and `c` the speed of light. -/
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
/-- A massless wave function `ψ` of helicity `1 / 2` gives a right-handed field. Its amplitude of
helicity `-1 / 2` is zero at every momentum. The chirality `γ⁵`, written `gamma5`, then keeps the
field at every event `x`. Here `E` is the nonzero energy of the reference momentum along the z
axis, and `c` the speed of light. -/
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

/-!

## F. The field determines the wave function

-/

variable {ℏ}

/-- A spin-1/2 wave function `ψ` vanishes almost everywhere for a measure `ν` on the orbit if the
chiral components of its spinor amplitudes do. Let `k` be the four-momentum on the orbit. The
spinor amplitude at `k` is `rep (L k) (ψ k)`, with `L k` the standard Lorentz transformation. -/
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

/-- The plane-wave integral at time zero determines the spin-1/2 wave function `ψ` on the
positive-energy mass shell. The measure is the invariant measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`. Let `k` be the four-momentum on the orbit. The standard
Lorentz transformation `L k` gives the spinor amplitude `rep (L k) (ψ k)`. Its chiral components
must be integrable. If the field vanishes at every event of time component zero, then `ψ`
vanishes almost everywhere. Each chiral component of the field is a spin-zero plane-wave
integral, and the spin-zero result applies to it. It needs a nonzero reduced Planck constant
`ℏ`. -/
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

/-- A spin-1/2 wave function `ψ` on the positive-energy mass shell gives the zero field if and only
if it vanishes almost everywhere. The measure is the invariant measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`. Let `k` be the four-momentum on the orbit. The chiral
components of the spinor amplitude `rep (L k) (ψ k)` must be integrable. Here `L k` is the
standard Lorentz transformation at `k`. It needs a nonzero reduced Planck constant `ℏ`. -/
lemma planeWaveIntegral_eq_zero_iff (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (massiveOrbitMeasure hq ht)) :
    planeWaveIntegral ℏ L (massiveOrbitMeasure hq ht) ψ = 0 ↔
      ψ =ᵐ[massiveOrbitMeasure hq ht] 0 := by
  refine ⟨fun h => ae_eq_zero_of_planeWaveIntegral_eq_zero L hq ht hℏ hψ fun x _ => congrFun h x,
    fun h => funext fun x => ?_⟩
  rw [planeWaveIntegral_def, Pi.zero_apply, integral_eq_zero_of_ae (h.mono fun k hk => by
    simp [hk]), map_zero]

/-- A spin-1/2 wave function on the positive-energy mass shell is determined by its field. Two
wave functions `ψ` and `φ` give the same plane-wave integral if and only if they agree almost
everywhere. The measure is the invariant measure `d³p / (2 p⁰)` of
`Lorentz.Vector.massiveOrbitMeasure`. Let `k` be the four-momentum on the orbit. The chiral
components of the spinor amplitudes `rep (L k) (ψ k)` and `rep (L k) (φ k)` must be integrable.
Here `L k` is the standard Lorentz transformation at `k`. It needs a nonzero reduced Planck
constant `ℏ`. -/
lemma planeWaveIntegral_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (massiveOrbitMeasure hq ht))
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) (massiveOrbitMeasure hq ht)) :
    planeWaveIntegral ℏ L (massiveOrbitMeasure hq ht) ψ =
      planeWaveIntegral ℏ L (massiveOrbitMeasure hq ht) φ ↔
        ψ =ᵐ[massiveOrbitMeasure hq ht] φ := by
  have hd : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) ((ψ - φ) k))) (massiveOrbitMeasure hq ht) := by
    refine (hψ.sub hφ).congr (ae_of_all _ fun k => ?_)
    simp
  rw [← sub_eq_zero, ← planeWaveIntegral_sub ℏ L _ hψ hφ,
    planeWaveIntegral_eq_zero_iff L hq ht hℏ hd, sub_ae_eq_zero]

end MassiveOrbit

section MasslessOrbit

open Lorentz.Vector (masslessOrbitMeasure)

variable (hq : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

/-- The plane-wave integral at time zero determines the spin-1/2 wave function `ψ` on the
positive-energy massless shell, for example of a massless Dirac particle. The measure is the
invariant measure `d³p / (2 ‖p‖)` of `Lorentz.Vector.masslessOrbitMeasure`, with `p` the spatial
momentum. Let `k` be the four-momentum on the orbit. The standard Lorentz transformation `L k`
gives the spinor amplitude `rep (L k) (ψ k)`. Its chiral components must be integrable. If the
field vanishes at every event of time component zero, then `ψ` vanishes almost everywhere. Each
chiral component of the field is a spin-zero plane-wave integral, and the spin-zero result
applies to it. It needs a nonzero reduced Planck constant `ℏ`. -/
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

/-- A spin-1/2 wave function `ψ` on the positive-energy massless shell gives the zero field if and
only if it vanishes almost everywhere. The measure is the invariant measure `d³p / (2 ‖p‖)` of
`Lorentz.Vector.masslessOrbitMeasure`, with `p` the spatial momentum. Let `k` be the
four-momentum on the orbit. The chiral components of the spinor amplitude `rep (L k) (ψ k)` must
be integrable. Here `L k` is the standard Lorentz transformation at `k`. It needs a nonzero
reduced Planck constant `ℏ`. -/
lemma planeWaveIntegral_masslessOrbitMeasure_eq_zero_iff (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (masslessOrbitMeasure hq ht)) :
    planeWaveIntegral ℏ L (masslessOrbitMeasure hq ht) ψ = 0 ↔
      ψ =ᵐ[masslessOrbitMeasure hq ht] 0 := by
  refine ⟨fun h => ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero L hq ht hℏ hψ
    fun x _ => congrFun h x, fun h => funext fun x => ?_⟩
  rw [planeWaveIntegral_def, Pi.zero_apply, integral_eq_zero_of_ae (h.mono fun k hk => by
    simp [hk]), map_zero]

/-- A spin-1/2 wave function on the positive-energy massless shell is determined by its field.
Two wave functions `ψ` and `φ` give the same plane-wave integral if and only if they agree almost
everywhere. The measure is the invariant measure `d³p / (2 ‖p‖)` of
`Lorentz.Vector.masslessOrbitMeasure`, with `p` the spatial momentum. Let `k` be the
four-momentum on the orbit. The chiral components of the spinor amplitudes `rep (L k) (ψ k)` and
`rep (L k) (φ k)` must be integrable. Here `L k` is the standard Lorentz transformation at `k`.
It needs a nonzero reduced Planck constant `ℏ`. -/
lemma planeWaveIntegral_masslessOrbitMeasure_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) q → momentumSpaceSolutions c m q}
    (hψ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (ψ k))) (masslessOrbitMeasure hq ht))
    (hφ : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) (φ k))) (masslessOrbitMeasure hq ht)) :
    planeWaveIntegral ℏ L (masslessOrbitMeasure hq ht) ψ =
      planeWaveIntegral ℏ L (masslessOrbitMeasure hq ht) φ ↔
        ψ =ᵐ[masslessOrbitMeasure hq ht] φ := by
  have hd : Integrable (fun k : MulAction.orbit (restricted 3) q =>
      chiralBasis.equivFun (rep (L k) ((ψ - φ) k))) (masslessOrbitMeasure hq ht) := by
    refine (hψ.sub hφ).congr (ae_of_all _ fun k => ?_)
    simp
  rw [← sub_eq_zero, ← planeWaveIntegral_sub ℏ L _ hψ hφ,
    planeWaveIntegral_masslessOrbitMeasure_eq_zero_iff L hq ht hℏ hd, sub_ae_eq_zero]

end MasslessOrbit

end Dirac

end Fermion
