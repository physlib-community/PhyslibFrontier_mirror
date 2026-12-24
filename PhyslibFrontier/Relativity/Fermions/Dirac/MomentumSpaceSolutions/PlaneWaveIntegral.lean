/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.DiracOperator
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep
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
- has chiral components that solve the Klein–Gordon equation with the mass term `⟪q, q⟫ₘ / ℏ²`.

The derivatives need the amplitudes to fall off at large momenta. We ask that their chiral
components, and `‖k‖` times their norm, are integrable, with `‖k‖` the Euclidean norm of the
four-momentum. For the Klein–Gordon equation we ask the same with `‖k‖ ^ 2`.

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

## iii. Table of contents

- A. The plane-wave integral
- B. Poincaré covariance
- C. Derivatives, the Dirac and Klein–Gordon equations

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

end Dirac

end Fermion
