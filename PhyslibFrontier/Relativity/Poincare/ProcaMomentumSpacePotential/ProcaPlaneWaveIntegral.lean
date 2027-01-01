/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.GaugeTransformation
public import PhyslibFrontier.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinOne
public import PhyslibFrontier.Relativity.Poincare.ProcaMomentumSpacePotential.Basic
/-!

# The real Proca field of a massive spin-one particle

## i. Overview

A massive particle of spin one, such as a massive photon, has a wave function `ψ` on the orbit of
the rest momentum `restMomentum c m`. Here `m` is the mass and `c` the speed of light. Its
momentum-space potential `Lorentz.ISL2C.procaMomentumSpacePotential` carries the polarization
vector at each momentum. The plane-wave integral of each of its components is a complex field on
spacetime, the Proca field. In this module we take its real part. This gives a real four-vector
potential, of Physlib's type `ElectromagneticPotential 3`. Its field strength is then Physlib's
`ElectromagneticPotential.toFieldStrength`.

The real field transforms as a four-vector field under Poincaré transformations of the wave
function. Each of its components solves the Klein–Gordon equation with the mass `m`. It satisfies
the Lorenz condition, so its divergence vanishes. Together these give the Proca equation. The
divergence of the field strength is minus the square of the mass times the speed of light divided
by the reduced Planck constant, times the potential. For a massless field this would be Maxwell's
equations in vacuum.

The real field is real-linear in the wave function. With the invariant measure `d³p / (2 p⁰)` on
the positive-energy mass shell, it determines the wave function, although it is only the real
part of the complex Proca field.

Built with the standard boosts `Lorentz.ISL2C.standardBoost`, the real field is a polar
four-vector field under parity. Reversing both the momentum and the polarization vector of the
wave function reflects the field by parity, `LorentzGroup.parity`, at the reflected event.
Time reversal reverses the momentum and replaces the polarization vector by its spin flip
`Lorentz.Vector.spinOneFlip`. This reflects the field by parity, at the event reflected in time,
`-(LorentzGroup.parity • x)`. So the time component of the field is even and its spatial
components are odd under time reversal, as for a vector potential.

The states of the one-particle Hilbert space of a massive spin-one particle have real Proca fields
too. Under the unitary action of the Poincaré cover, the real field of a state transforms as a
four-vector field. The states whose real Proca fields are smooth solutions of the Proca equation
are dense. The real field also determines the state.

The field strength of the real field transforms as a tensor field, and each of its components
solves the Klein–Gordon equation. Unlike the field strength of the photon, it determines the
potential, through the Proca equation. So the field strength determines the wave function and the
state as well. Two real Proca fields that differ by a gauge transformation come from the same wave
function, so a massive vector field has no gauge freedom.

Reversing the momentum and the polarization vector of the wave function reflects the field
strength by parity, as a tensor field, at the reflected event. So its electric components, those
with one time index, change sign, and its magnetic components are kept. Time reversal of the wave
function gives minus the parity-reflected field strength, at the event reflected in time. So the
electric components are kept and the magnetic ones change sign.

## ii. Key results

- `ElectromagneticPotential.procaPlaneWaveIntegral` : the real Proca field of a massive spin-one
  wave function.
- `ElectromagneticPotential.procaPlaneWaveIntegral_inducedRepresentation` : it transforms as a
  four-vector field under Poincaré transformations.
- `ElectromagneticPotential.procaPlaneWaveIntegral_standardBoost_neg_momentumReversal` :
  reversing the momentum and the polarization vector reflects it by parity.
- `ElectromagneticPotential.procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal` :
  reversing the momentum and flipping the polarization vector reverses it in time.
- `ElectromagneticPotential.dAlembertian_procaPlaneWaveIntegral_apply` : each component solves
  the Klein–Gordon equation.
- `ElectromagneticPotential.sum_deriv_procaPlaneWaveIntegral_apply_eq_zero` : it satisfies the
  Lorenz condition.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral` : it solves the
  Proca equation.
- `ElectromagneticPotential.contDiff_procaPlaneWaveIntegral_of_integrable_pow_mul_norm` : it is
  `N` times continuously differentiable when the wave function has finite moments up to order
  `N + 1`.
- `ElectromagneticPotential.toFieldStrength_procaPlaneWaveIntegral_inducedRepresentation` : its
  field strength transforms as a tensor field under Poincaré transformations.
- `ElectromagneticPotential.dAlembertian_toFieldStrength_eval_procaPlaneWaveIntegral` : each
  component of its field strength solves the Klein–Gordon equation.
- `toFieldStrength_procaPlaneWaveIntegral_standardBoost_neg_momentumReversal` : reversing the
  momentum and the polarization vector reflects the field strength by parity.
- `toFieldStrength_procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal` :
  reversing the momentum and flipping the polarization vector reverses the field strength in time.
- `ElectromagneticPotential.procaPlaneWaveIntegral_inj` : it determines the wave function.
- `ElectromagneticPotential.procaPlaneWaveIntegral_inducedUnitaryRepresentationSpinOne` : the
  real Proca field of a state transforms as a four-vector field under the unitary action.
- `dense_contDiff_and_sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral` : the states whose
  real Proca fields are smooth solutions of the Proca equation are dense.
- `ElectromagneticPotential.procaPlaneWaveIntegral_coeFn_inj` : the real Proca field determines
  the state.
- `ElectromagneticPotential.toFieldStrength_procaPlaneWaveIntegral_inj` : the field strength of
  the real Proca field determines the wave function.
- `ElectromagneticPotential.ae_eq_of_procaPlaneWaveIntegral_eq_gaugeTransform` : real Proca fields
  that differ by a gauge transformation come from the same wave function.
- `toFieldStrength_procaPlaneWaveIntegral_inducedUnitaryRepresentationSpinOne` : the field strength
  of the real Proca field of a state transforms as a tensor field under the unitary action.
- `ElectromagneticPotential.toFieldStrength_procaPlaneWaveIntegral_coeFn_inj` : the field strength
  of the real Proca field determines the state.

## iii. Table of contents

- A. The real Proca field
- B. The Klein–Gordon equation and the Lorenz condition
- C. The Proca equation
- D. The field strength
- E. The real field determines the wave function
- F. The real Proca field of a one-particle state
- G. The field strength determines the state

## iv. References

* Wikipedia, Proca action, section "Equation". The Proca equation, and its split into the Lorenz
  condition and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Proca_action#Equation>. [ref: wikipedia_proca_action]
* Wikipedia, Proca action, section "Gauge fixing". For nonzero mass the Proca field is not
  invariant under the gauge transformations of electromagnetism.
  <https://en.wikipedia.org/wiki/Proca_action#Gauge_fixing>. [ref: wikipedia_proca_action]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations. A massive field satisfies the Klein–Gordon
  equation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Parity (physics), section Quantum field theory, vector fields and their
  odd intrinsic parity under parity.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_field_theory>.
  [ref: wikipedia_parity_physics]
* Wikipedia, T-symmetry, section Effect of time reversal on some variables of classical physics,
  subsections Even and Odd, the electric potential is even and the vector potential is odd under
  time reversal. <https://en.wikipedia.org/wiki/T-symmetry#Odd>. [ref: wikipedia_t_symmetry]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open SpaceTime Lorentz Lorentz.Vector LorentzGroup MeasureTheory MatrixGroups
open TensorSpecies.Tensor (toScalar)
open Lorentz.ISL2C (procaMomentumSpacePotential)
open scoped ContDiff

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The real Proca field

-/

/-- The real Proca field of the massive spin-one wave function `ψ`. The wave function lives on
the orbit of the rest momentum `restMomentum c m`, of a particle of mass `m`. Here `c` is the speed
of light. The standard Lorentz transformation `L k` carries the rest momentum to the momentum `k`.
For each spacetime index `μ`, the component `μ` of the field is the real part of the plane-wave
integral of the component `μ` of the momentum-space potential, with the measure `ρ` on the orbit.
Here `ℏ` is the reduced Planck constant. -/
noncomputable def procaPlaneWaveIntegral (ℏ : ℝ)
    (L : ISL2C.StandardLorentzTransformation (restMomentum c m : Vector 3))
    (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)) :
    ElectromagneticPotential 3 where
  val x := ⟨fun μ => (ISL2C.planeWaveIntegral ℏ ρ
    (fun k => procaMomentumSpacePotential L ψ k μ) x).re⟩

variable (ℏ : ℝ) (L : ISL2C.StandardLorentzTransformation (restMomentum c m : Vector 3))
  (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))

/-- The component `μ` of the real Proca field of the massive spin-one wave function `ψ` at the
event `x` is the real part of the plane-wave integral of the component `μ` of the momentum-space
potential. Here `μ` is a spacetime index, `L` gives the standard Lorentz transformations and `ρ`
is the measure on the orbit. -/
lemma procaPlaneWaveIntegral_apply_apply
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    procaPlaneWaveIntegral ℏ L ρ ψ x μ =
      (ISL2C.planeWaveIntegral ℏ ρ (fun k => procaMomentumSpacePotential L ψ k μ) x).re := rfl

/-- Each component of the real Proca field of the massive spin-one wave function `ψ` is the real
part of the corresponding component of the complex Proca field. Here `μ` is a spacetime index. -/
lemma procaPlaneWaveIntegral_apply_eq_comp
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (μ : Fin 1 ⊕ Fin 3) :
    (fun x => procaPlaneWaveIntegral ℏ L ρ ψ x μ) =
      Complex.reCLM ∘ ISL2C.planeWaveIntegral ℏ ρ
        (fun k => procaMomentumSpacePotential L ψ k μ) :=
  funext fun x => procaPlaneWaveIntegral_apply_apply ℏ L ρ ψ x μ

/-- Massive spin-one wave functions `ψ` and `φ` that agree almost everywhere for the measure `ρ`
on the orbit have the same real Proca field. -/
lemma procaPlaneWaveIntegral_congr_ae
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (h : ψ =ᵐ[ρ] φ) :
    procaPlaneWaveIntegral ℏ L ρ ψ = procaPlaneWaveIntegral ℏ L ρ φ := by
  ext x μ
  rw [procaPlaneWaveIntegral_apply_apply, procaPlaneWaveIntegral_apply_apply]
  refine congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_congr_ae ℏ ρ ?_) x)
  exact h.mono fun k hk => by simp only [ISL2C.procaMomentumSpacePotential_def, hk]

/-- The real Proca field of the sum of two massive spin-one wave functions `ψ` and `φ` is the sum
of their real Proca fields. Each component of their momentum-space potentials must be integrable
for the measure `ρ` on the orbit. -/
lemma procaPlaneWaveIntegral_add
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hφ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L φ k μ) ρ) :
    procaPlaneWaveIntegral ℏ L ρ (ψ + φ) =
      procaPlaneWaveIntegral ℏ L ρ ψ + procaPlaneWaveIntegral ℏ L ρ φ := by
  ext x μ
  rw [ElectromagneticPotential.add_apply, Vector.apply_add, procaPlaneWaveIntegral_apply_apply,
    procaPlaneWaveIntegral_apply_apply, procaPlaneWaveIntegral_apply_apply, ← Complex.add_re]
  simp only [ISL2C.procaMomentumSpacePotential_add]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_add ℏ ρ (hψ μ) (hφ μ)) x)

/-- The real Proca field of the difference of two massive spin-one wave functions `ψ` and `φ` is
the difference of their real Proca fields. Each component of their momentum-space potentials must
be integrable for the measure `ρ` on the orbit. -/
lemma procaPlaneWaveIntegral_sub
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hφ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L φ k μ) ρ) :
    procaPlaneWaveIntegral ℏ L ρ (ψ - φ) =
      procaPlaneWaveIntegral ℏ L ρ ψ - procaPlaneWaveIntegral ℏ L ρ φ := by
  ext x μ
  rw [ElectromagneticPotential.sub_apply, Vector.apply_sub, procaPlaneWaveIntegral_apply_apply,
    procaPlaneWaveIntegral_apply_apply, procaPlaneWaveIntegral_apply_apply, ← Complex.sub_re]
  simp only [ISL2C.procaMomentumSpacePotential_sub]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_sub ℏ ρ (hψ μ) (hφ μ)) x)

/-- The real Proca field of a massive spin-one wave function `ψ` transforms as a four-vector
field. The mass `m` is nonzero. Transform the wave function by the Poincaré transformation `g`,
through the induced representation of the spin-one representation. The standard Lorentz
transformations `L` are measurable, and the measure `ρ` on the orbit is Lorentz invariant. Each
component of the momentum-space potential is integrable. Write `Λ` for
`toLorentzGroup g.lorentz`. The new field at the event `x` is `Λ` applied to the old field at the
event `g⁻¹ • x`, which `g` moves to `x`. -/
lemma procaPlaneWaveIntegral_inducedRepresentation (hm : m ≠ 0)
    [SMulInvariantMeasure (restricted 3)
      (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ρ]
    (hL : Measurable fun p => (L p).1) (g : ISL2C)
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ ν, Integrable (fun k => procaMomentumSpacePotential L ψ k ν) ρ) (x : SpaceTime 3) :
    procaPlaneWaveIntegral ℏ L ρ
        (ISL2C.inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ) x =
      SL2C.toLorentzGroup g.lorentz • procaPlaneWaveIntegral ℏ L ρ ψ (g⁻¹ • x) := by
  ext μ
  rw [procaPlaneWaveIntegral_apply_apply, smul_eq_sum,
    ISL2C.planeWaveIntegral_procaMomentumSpacePotential_inducedRepresentation L hm ℏ ρ hL g hψ,
    Complex.re_sum]
  simp only [Complex.re_ofReal_mul, procaPlaneWaveIntegral_apply_apply]

/-- Reversing both the momentum and the polarization vector of a massive spin-one wave function
`ψ` reflects its real Proca field by parity, as a polar four-vector field, when it is built with
the standard boosts and a measure `ρ` on the orbit that is kept by momentum reversal. -/
lemma procaPlaneWaveIntegral_standardBoost_neg_momentumReversal (hm : 0 < m)
    (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (x : SpaceTime 3) :
    procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ (fun k => -ψ (momentumReversal _ k)) x =
      (parity : LorentzGroup 3) • procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ ψ
        ((parity : LorentzGroup 3) • x) := by
  ext μ
  rw [procaPlaneWaveIntegral_apply_apply, parity_smul_apply,
    ISL2C.planeWaveIntegral_procaMomentumSpacePotential_standardBoost_neg_momentumReversal hm ℏ hρ,
    Complex.re_ofReal_mul, procaPlaneWaveIntegral_apply_apply]

/-- Reversing the momentum of a massive spin-one wave function `ψ` and flipping its polarization
vector by `spinOneFlip` reverses its real Proca field in time, as a vector potential, when it is
built with the standard boosts and a measure `ρ` on the orbit that is kept by momentum
reversal. -/
lemma procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal (hm : 0 < m)
    (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (x : SpaceTime 3) :
    procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
        (fun k => spinOneFlip (ψ (momentumReversal _ k))) x =
      (parity : LorentzGroup 3) • procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ ψ
        (-((parity : LorentzGroup 3) • x)) := by
  ext μ
  rw [procaPlaneWaveIntegral_apply_apply, parity_smul_apply,
    ISL2C.planeWaveIntegral_procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal
      hm ℏ hρ, Complex.re_ofReal_mul, Complex.conj_re, procaPlaneWaveIntegral_apply_apply]

/-- The real Proca field of a massive spin-one wave function is differentiable. -/
lemma differentiable_procaPlaneWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) :
    Differentiable ℝ (procaPlaneWaveIntegral ℏ L ρ ψ) := by
  refine (differentiable_vector _).mp fun μ => ?_
  rw [procaPlaneWaveIntegral_apply_eq_comp]
  exact Complex.reCLM.differentiable.comp
    (ISL2C.differentiable_planeWaveIntegral ℏ ρ (hψ μ) (hψ₁ μ))

/-- The real Proca field of a massive spin-one wave function `ψ` is twice continuously
differentiable. This needs every component of the momentum-space potential to be integrable for
the measure `ρ` on the orbit, and also its modulus times `‖k‖ ^ 2`. Here `k` is the four-momentum
on the orbit and `‖k‖` its Euclidean norm. -/
lemma contDiff_procaPlaneWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) :
    ContDiff ℝ 2 (procaPlaneWaveIntegral ℏ L ρ ψ) := by
  refine (contDiff_vector _).mp fun μ => ?_
  rw [procaPlaneWaveIntegral_apply_eq_comp]
  exact Complex.reCLM.contDiff.comp (ISL2C.contDiff_two_planeWaveIntegral ℏ ρ (hψ μ) (hψ₂ μ))

/-- The real Proca field of a massive spin-one wave function `ψ` is `N` times continuously
differentiable when `ψ` has finite moments up to order `N + 1`. That is, `‖k‖ ^ (n + 1) * ‖ψ k‖`
is integrable for the measure `ρ` on the orbit, for every natural number `n ≤ N`. Here `k` is the
four-momentum on the orbit and `‖k‖` its Euclidean norm. The mass `m` is nonzero and the standard
Lorentz transformations `L` are measurable. -/
lemma contDiff_procaPlaneWaveIntegral_of_integrable_pow_mul_norm (hm : m ≠ 0)
    (hL : Measurable fun p => (L p).1) {N : ℕ∞}
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : AEStronglyMeasurable ψ ρ)
    (hn : ∀ n : ℕ, n ≤ N → Integrable
      (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ ^ (n + 1) * ‖ψ k‖) ρ) :
    ContDiff ℝ N (procaPlaneWaveIntegral ℏ L ρ ψ) := by
  refine (contDiff_vector _).mp fun μ => ?_
  rw [procaPlaneWaveIntegral_apply_eq_comp]
  exact Complex.reCLM.contDiff.comp
    (ISL2C.contDiff_planeWaveIntegral_procaMomentumSpacePotential L hm ℏ ρ hL hψ hn μ)

/-!

## B. The Klein–Gordon equation and the Lorenz condition

-/

/-- Each component of the real Proca field of a massive spin-one wave function `ψ` solves the
Klein–Gordon equation with the mass `m`. The d'Alembertian sends the component `ν` to
`-(m * c.val / ℏ) ^ 2` times itself. Here `c` is the speed of light and `ℏ` the reduced Planck
constant. This needs every component of the momentum-space potential to be integrable for the
measure `ρ` on the orbit, and also its modulus times `‖k‖ ^ 2`, where `k` is the four-momentum on
the orbit. -/
lemma dAlembertian_procaPlaneWaveIntegral_apply
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) (ν : Fin 1 ⊕ Fin 3) :
    dAlembertian (fun y => procaPlaneWaveIntegral ℏ L ρ ψ y ν) =
      (-(m * c.val / ℏ) ^ 2) • fun y => procaPlaneWaveIntegral ℏ L ρ ψ y ν := by
  rw [procaPlaneWaveIntegral_apply_eq_comp, dAlembertian_clm_comp _
    (ISL2C.contDiff_two_planeWaveIntegral ℏ ρ (hψ ν) (hψ₂ ν)),
    ISL2C.dAlembertian_planeWaveIntegral_procaMomentumSpacePotential L ℏ ρ ν (hψ ν) (hψ₂ ν)]
  funext y
  rw [Function.comp_apply, Pi.smul_apply, Pi.smul_apply, Function.comp_apply,
    Complex.reCLM_apply, Complex.reCLM_apply, Complex.smul_re, div_pow]

/-- The real Proca field of a massive spin-one wave function `ψ` satisfies the Lorenz condition.
The sum over the spacetime index `μ` of the derivative along the coordinate `μ` of the component
`μ` vanishes. This needs every component of the momentum-space potential to be integrable for the
measure `ρ` on the orbit, and also its modulus times `‖k‖ ^ 2`, where `k` is the four-momentum on
the orbit. -/
lemma sum_deriv_procaPlaneWaveIntegral_apply_eq_zero
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) :
    ∑ μ, ∂_ μ (fun y => procaPlaneWaveIntegral ℏ L ρ ψ y μ) = 0 := by
  have hψ₁ (μ : Fin 1 ⊕ Fin 3) := (hψ μ).mul_norm_of_integrable_sq_mul_norm
    (aestronglyMeasurable_norm_orbit ρ) (hψ₂ μ)
  have h0 := ISL2C.sum_deriv_planeWaveIntegral_procaMomentumSpacePotential_eq_zero L ℏ ρ hψ hψ₁
  simp only [procaPlaneWaveIntegral_apply_eq_comp, deriv_clm_comp _ Complex.reCLM
    (ISL2C.differentiable_planeWaveIntegral ℏ ρ (hψ _) (hψ₁ _))]
  funext y
  simpa only [Finset.sum_apply, Function.comp_apply, Pi.zero_apply, map_sum, map_zero] using
    congrArg Complex.reCLM (congrFun h0 y)

/-!

## C. The Proca equation

-/

/-- The real Proca field of a massive spin-one wave function `ψ` solves the Proca equation with the
mass `m`. For each spacetime index `ν`, the divergence of the components `μ ν` of its field
strength is `-(m * c.val / ℏ) ^ 2` times its component `ν`. Here `c` is the speed of light and `ℏ`
the reduced Planck constant. This needs every component of the momentum-space potential to be
integrable for the measure `ρ` on the orbit, and also its modulus times `‖k‖ ^ 2`, where `k` is the
four-momentum on the orbit. -/
lemma sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) :
    ∑ μ, ∂_ μ (fun x => toScalar
        {(procaPlaneWaveIntegral ℏ L ρ ψ).toFieldStrength x | [μ] [ν]}ᵀ) x =
      -(m * c.val / ℏ) ^ 2 * procaPlaneWaveIntegral ℏ L ρ ψ x ν :=
  sum_deriv_toFieldStrength_eval_eq_neg_sq_mul (contDiff_procaPlaneWaveIntegral ℏ L ρ hψ hψ₂)
    (dAlembertian_procaPlaneWaveIntegral_apply ℏ L ρ hψ hψ₂)
    (sum_deriv_procaPlaneWaveIntegral_apply_eq_zero ℏ L ρ hψ hψ₂) x ν

/-!

## D. The field strength

The field strength of the real Proca field is Physlib's `toFieldStrength`. It transforms as a
tensor field under Poincaré transformations of the wave function. Each of its components solves
the Klein–Gordon equation with the mass `m`. With the standard boosts, reversing the momentum of
the wave function reflects the field strength by parity or reverses it in time.

-/

/-- The field strength of the real Proca field of a massive spin-one wave function transforms as a
tensor field under Poincaré transformations. -/
lemma toFieldStrength_procaPlaneWaveIntegral_inducedRepresentation (hm : m ≠ 0)
    [SMulInvariantMeasure (restricted 3)
      (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ρ]
    (hL : Measurable fun p => (L p).1) (g : ISL2C)
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) (x : SpaceTime 3) :
    (procaPlaneWaveIntegral ℏ L ρ
        (ISL2C.inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ)).toFieldStrength x =
      SL2C.toLorentzGroup g.lorentz •
        (procaPlaneWaveIntegral ℏ L ρ ψ).toFieldStrength (g⁻¹ • x) := by
  have hg (y : SpaceTime 3) :
      g⁻¹ • y = (SL2C.toLorentzGroup g.lorentz)⁻¹ • (y - g.translation) := by
    rw [ISL2C.smul_def, ISL2C.lorentz_inv, ISL2C.translation_inv, map_inv, smul_sub,
      sub_eq_add_neg]
  have hA : procaPlaneWaveIntegral ℏ L ρ
      (ISL2C.inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ) =
      ⟨fun y => (SL2C.toLorentzGroup g.lorentz • procaPlaneWaveIntegral ℏ L ρ ψ)
        (y - g.translation)⟩ := by
    ext y μ
    rw [procaPlaneWaveIntegral_inducedRepresentation ℏ L ρ hm hL g hψ y, hg]
    rfl
  rw [hA, toFieldStrength_comp_sub,
    toFieldStrength_equivariant _ _ (differentiable_procaPlaneWaveIntegral ℏ L ρ hψ hψ₁), hg]

/-- Each component of the field strength of the real Proca field of a massive spin-one wave
function solves the Klein–Gordon equation with the mass `m`. -/
lemma dAlembertian_toFieldStrength_eval_procaPlaneWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) ρ)
    (hψ₃ : ∀ n : ℕ, n ≤ 3 → ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ n * ‖procaMomentumSpacePotential L ψ k μ‖)
      ρ) (μ ν : Fin 1 ⊕ Fin 3) :
    dAlembertian (fun x => toScalar
        {(procaPlaneWaveIntegral ℏ L ρ ψ).toFieldStrength x | [μ] [ν]}ᵀ) =
      (-(m * c.val / ℏ) ^ 2) • fun x => toScalar
        {(procaPlaneWaveIntegral ℏ L ρ ψ).toFieldStrength x | [μ] [ν]}ᵀ := by
  have hC : ContDiff ℝ 3 (procaPlaneWaveIntegral ℏ L ρ ψ) := by
    refine (contDiff_vector _).mp fun σ => ?_
    rw [procaPlaneWaveIntegral_apply_eq_comp]
    exact Complex.reCLM.contDiff.comp
      (ISL2C.contDiff_planeWaveIntegral ℏ ρ fun n hn => hψ₃ n (by exact_mod_cast hn) σ)
  exact dAlembertian_toFieldStrength_eval hC
    (dAlembertian_procaPlaneWaveIntegral_apply ℏ L ρ hψ (hψ₃ 2 (by norm_num))) μ ν

/-- Reversing both the momentum and the polarization vector of a massive spin-one wave function
reflects the field strength of its real Proca field by parity, as a tensor field. -/
lemma toFieldStrength_procaPlaneWaveIntegral_standardBoost_neg_momentumReversal (hm : 0 < m)
    (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable
      (fun k => procaMomentumSpacePotential (ISL2C.standardBoost c hm) ψ k μ) ρ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential (ISL2C.standardBoost c hm) ψ k μ‖) ρ)
    (x : SpaceTime 3) :
    (procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
        (fun k => -ψ (momentumReversal _ k))).toFieldStrength x =
      (parity : LorentzGroup 3) • (procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
        ψ).toFieldStrength ((parity : LorentzGroup 3) • x) := by
  have hA : procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
      (fun k => -ψ (momentumReversal _ k)) =
        (parity : LorentzGroup 3) • procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ ψ := by
    ext y μ
    rw [procaPlaneWaveIntegral_standardBoost_neg_momentumReversal ℏ ρ hm hρ ψ y, action_val,
      inv_eq_of_mul_eq_one_right parity_mul_parity]
  rw [hA, toFieldStrength_parity_smul _ (differentiable_procaPlaneWaveIntegral ℏ _ ρ hψ hψ₁)]

/-- Reversing the momentum of a massive spin-one wave function and flipping its polarization
vector by `spinOneFlip` reverses the field strength of its real Proca field in time. -/
lemma toFieldStrength_procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal
    (hm : 0 < m) (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable
      (fun k => procaMomentumSpacePotential (ISL2C.standardBoost c hm) ψ k μ) ρ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential (ISL2C.standardBoost c hm) ψ k μ‖) ρ)
    (x : SpaceTime 3) :
    (procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
        (fun k => spinOneFlip (ψ (momentumReversal _ k)))).toFieldStrength x =
      -((parity : LorentzGroup 3) • (procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
        ψ).toFieldStrength (-((parity : LorentzGroup 3) • x))) := by
  set A := procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ ψ
  have hA : procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) ρ
      (fun k => spinOneFlip (ψ (momentumReversal _ k))) =
        ⟨fun y => ((parity : LorentzGroup 3) • A) (-y)⟩ := by
    ext y μ
    rw [procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal ℏ ρ hm hρ ψ y]
    simp only [action_val, inv_eq_of_mul_eq_one_right parity_mul_parity, Vector.smul_neg, A]
  rw [hA, toFieldStrength_comp_neg _
      (differentiable_action _ _ (differentiable_procaPlaneWaveIntegral ℏ _ ρ hψ hψ₁)),
    toFieldStrength_parity_smul _ (differentiable_procaPlaneWaveIntegral ℏ _ ρ hψ hψ₁),
    Vector.smul_neg]

/-!

## E. The real field determines the wave function

A real field mixes the positive-frequency plane waves with their complex conjugates. On the
positive-energy mass shell the real part of each component still determines its momentum-space
amplitude (`Lorentz.ISL2C.ae_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero`). The
momentum-space potential determines the polarization vector at each momentum. So the real Proca
field determines the wave function.

-/

section MassiveOrbit

variable {ℏ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The real Proca field of the massive spin-one wave function `ψ` vanishes if and only if `ψ`
vanishes almost everywhere. The measure is the invariant measure `d³p / (2 p⁰)` on the
positive-energy mass shell of the mass `m`. Each component of the momentum-space potential must be
integrable, and also its norm times `‖k‖`. Here `k` is the four-momentum on the orbit and `‖k‖`
its Euclidean norm. The reduced Planck constant `ℏ` is nonzero. -/
lemma procaPlaneWaveIntegral_eq_zero_iff (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) μₘ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L ψ k μ‖)
      μₘ) :
    procaPlaneWaveIntegral ℏ L μₘ ψ = 0 ↔ ψ =ᵐ[μₘ] 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hμ (μ : Fin 1 ⊕ Fin 3) : (fun k => procaMomentumSpacePotential L ψ k μ) =ᵐ[μₘ] 0 :=
      ISL2C.ae_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero _ _ hℏ (hψ μ) (hψ₁ μ)
        fun x => by
          rw [← procaPlaneWaveIntegral_apply_apply, h, zero_apply, Lorentz.Vector.zero_apply]
    filter_upwards [ae_all_iff.2 hμ] with k hk
    exact (ISL2C.forall_procaMomentumSpacePotential_eq_zero_iff L ψ k).1 hk
  · rw [procaPlaneWaveIntegral_congr_ae ℏ L μₘ h]
    ext x μ
    rw [procaPlaneWaveIntegral_apply_apply, zero_apply, Lorentz.Vector.zero_apply,
      ISL2C.planeWaveIntegral_def]
    simp [ISL2C.procaMomentumSpacePotential_def]

/-- The real Proca field determines the massive spin-one wave function. Two wave functions `ψ` and
`φ` give the same real Proca field if and only if they agree almost everywhere. The measure is the
invariant measure `d³p / (2 p⁰)` on the positive-energy mass shell of the mass `m`. Each component
of both momentum-space potentials must be integrable, and also its norm times `‖k‖`. Here `k` is
the four-momentum on the orbit and `‖k‖` its Euclidean norm. The reduced Planck constant `ℏ` is
nonzero. -/
lemma procaPlaneWaveIntegral_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) μₘ)
    (hψ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L ψ k μ‖)
      μₘ)
    (hφ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L φ k μ) μₘ)
    (hφ₁ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L φ k μ‖)
      μₘ) :
    procaPlaneWaveIntegral ℏ L μₘ ψ = procaPlaneWaveIntegral ℏ L μₘ φ ↔ ψ =ᵐ[μₘ] φ := by
  have hd (μ : Fin 1 ⊕ Fin 3) :
      Integrable (fun k => procaMomentumSpacePotential L (ψ - φ) k μ) μₘ :=
    ((hψ μ).sub (hφ μ)).congr (ae_of_all _ fun k =>
      (ISL2C.procaMomentumSpacePotential_sub L ψ φ k μ).symm)
  have hd₁ (μ : Fin 1 ⊕ Fin 3) : Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L (ψ - φ) k μ‖) μₘ := by
    refine ((hψ₁ μ).add (hφ₁ μ)).mono' ((aestronglyMeasurable_norm_orbit μₘ).mul
      (hd μ).aestronglyMeasurable.norm) (ae_of_all _ fun k => ?_)
    rw [ISL2C.procaMomentumSpacePotential_sub, norm_mul, norm_norm, norm_norm, Pi.add_apply,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  rw [← sub_eq_zero, ← procaPlaneWaveIntegral_sub ℏ L _ hψ hφ,
    procaPlaneWaveIntegral_eq_zero_iff L hm hℏ hd hd₁, sub_ae_eq_zero]

/-!

## F. The real Proca field of a one-particle state

The one-particle Hilbert space of a massive particle of spin one is the space of square integrable
wave functions for the invariant measure `d³p / (2 p⁰)`. The Poincaré cover acts on it by the
unitary representation `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne`. The real Proca field
of a state is the real Proca field of its wave function.

-/

variable (ℏ) in
/-- The real Proca field of a state of the massive spin-one particle transforms as a four-vector
field under the unitary action of the Poincaré cover. The mass `m` is positive and `ℏ` is the
reduced Planck constant. The standard Lorentz transformations are the boosts from rest
`standardBoost`. The Poincaré transformation `g` in `ISL(2, ℂ)` acts on the state `f`, whose wave
function is `⇑f`. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean norm. The
function `‖k‖ * ‖f k‖` is integrable. The real field of the transformed state at the event `x` is
`toLorentzGroup g.lorentz` applied to the old real field at the event `g⁻¹ • x`. -/
lemma procaPlaneWaveIntegral_inducedUnitaryRepresentationSpinOne (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f k‖) μₘ) (x : SpaceTime 3) :
    procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) μₘ
        ⇑(ISL2C.inducedUnitaryRepresentationSpinOne ℏ c hm g f) x =
      SL2C.toLorentzGroup g.lorentz •
        procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) μₘ ⇑f (g⁻¹ • x) := by
  rw [procaPlaneWaveIntegral_congr_ae ℏ _ μₘ
    (ISL2C.coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm g f)]
  exact procaPlaneWaveIntegral_inducedRepresentation ℏ _ μₘ hm.ne'
    (ISL2C.measurable_coe_standardBoost hm) g (ISL2C.integrable_procaMomentumSpacePotential _
      hm.ne' (ISL2C.measurable_coe_standardBoost hm) (Lp.aestronglyMeasurable f) hf) x

variable (ℏ) in
/-- The states of a massive particle of spin one whose real Proca fields are smooth solutions of
the Proca equation are dense in its one-particle Hilbert space. The mass `m` is positive and `ℏ`
is the reduced Planck constant. The standard Lorentz transformations `L` are measurable. For these
states, take the field strength of the real Proca field. For each spacetime index `ν`, the sum
over the spacetime index `μ` of the derivative along `μ` of its components `μ ν` is
`-(m * c.val / ℏ) ^ 2` times the component `ν` of the real field. Here `c` is the speed of
light. -/
lemma dense_contDiff_and_sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral
    (hL : Measurable fun p => (L p).1) :
    Dense {f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ |
      ContDiff ℝ ∞ (procaPlaneWaveIntegral ℏ L μₘ ⇑f) ∧
        ∀ (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3), ∑ μ, ∂_ μ (fun x => toScalar
          {(procaPlaneWaveIntegral ℏ L μₘ ⇑f).toFieldStrength x | [μ] [ν]}ᵀ) x =
            -(m * c.val / ℏ) ^ 2 * procaPlaneWaveIntegral ℏ L μₘ ⇑f x ν} := by
  refine (Lorentz.Vector.dense_setOf_forall_integrable_pow_mul_norm
    (E := EuclideanSpace ℂ (Fin 3))
    (causallyFollows_zero_of_mem_massShell (restMomentum_mem_massShell hm))
    fun r => (massiveOrbitMeasure_setOf_timeComponent_le_lt_top _ _ r).ne).mono fun f hf => ?_
  have hf' := Lp.aestronglyMeasurable f
  refine ⟨contDiff_procaPlaneWaveIntegral_of_integrable_pow_mul_norm ℏ L μₘ hm.ne' hL hf'
    fun n _ => hf (n + 1), fun x ν => ?_⟩
  exact sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral ℏ L μₘ
    (ISL2C.integrable_procaMomentumSpacePotential L hm.ne' hL hf' (by simpa using hf 1))
    (ISL2C.integrable_pow_mul_norm_procaMomentumSpacePotential L hm.ne' hL hf' (n := 2) (hf 3)) x ν

/-- Two states `f` and `f'` of a massive particle of spin one have the same real Proca field only
if they are equal. The mass `m` is positive and the reduced Planck constant `ℏ` is nonzero. The
standard Lorentz transformations `L` are measurable. Here `k` is the four-momentum on the orbit and
`‖k‖` its Euclidean norm. For both states, `‖k‖` and `‖k‖ ^ 2` times the norm of the wave function
are integrable. -/
lemma procaPlaneWaveIntegral_coeFn_inj (hℏ : ℏ ≠ 0) (hL : Measurable fun p => (L p).1)
    {f f' : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ}
    (hf₁ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₂ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ 2 * ‖f k‖) μₘ)
    (hf₁' : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f' k‖) μₘ)
    (hf₂' : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ 2 * ‖f' k‖) μₘ) :
    procaPlaneWaveIntegral ℏ L μₘ ⇑f = procaPlaneWaveIntegral ℏ L μₘ ⇑f' ↔ f = f' := by
  have h (g : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
      (hg₂ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ ^ 2 * ‖g k‖) μₘ) (μ : Fin 1 ⊕ Fin 3) :
      Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        ‖(k : Vector 3)‖ * ‖procaMomentumSpacePotential L ⇑g k μ‖) μₘ := by
    simpa using ISL2C.integrable_pow_mul_norm_procaMomentumSpacePotential L hm.ne' hL
      (Lp.aestronglyMeasurable g) (n := 1) hg₂ μ
  rw [procaPlaneWaveIntegral_inj L hm hℏ
    (ISL2C.integrable_procaMomentumSpacePotential L hm.ne' hL (Lp.aestronglyMeasurable f) hf₁)
    (h f hf₂)
    (ISL2C.integrable_procaMomentumSpacePotential L hm.ne' hL (Lp.aestronglyMeasurable f') hf₁')
    (h f' hf₂'), Lp.ext_iff]

/-!

## G. The field strength determines the state

The field strength of the real Proca field determines the field itself, through the Proca
equation. So it determines the wave function and the state too. In particular two real Proca
fields that differ by a gauge transformation come from the same wave function. A massive vector
field has no gauge freedom.

-/

/-- The field strength of the real Proca field determines the massive spin-one wave function. -/
lemma toFieldStrength_procaPlaneWaveIntegral_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) μₘ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      μₘ)
    (hφ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L φ k μ) μₘ)
    (hφ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L φ k μ‖)
      μₘ) :
    (procaPlaneWaveIntegral ℏ L μₘ ψ).toFieldStrength =
      (procaPlaneWaveIntegral ℏ L μₘ φ).toFieldStrength ↔ ψ =ᵐ[μₘ] φ := by
  have h₁ {χ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3)}
      (hχ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L χ k μ) μₘ)
      (hχ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
        (restMomentum c m : Vector 3) =>
          ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L χ k μ‖) μₘ) (μ : Fin 1 ⊕ Fin 3) :=
    (hχ μ).mul_norm_of_integrable_sq_mul_norm (aestronglyMeasurable_norm_orbit μₘ) (hχ₂ μ)
  rw [← procaPlaneWaveIntegral_inj L hm hℏ hψ (h₁ hψ hψ₂) hφ (h₁ hφ hφ₂)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact eq_of_toFieldStrength_eq_of_sum_deriv_toFieldStrength_eval_eq
    (div_ne_zero (mul_ne_zero hm.ne' c.val_ne_zero) hℏ)
    (sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral ℏ L μₘ hψ hψ₂)
    (sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral ℏ L μₘ hφ hφ₂) h

/-- Two massive spin-one wave functions whose real Proca fields differ by a gauge transformation
agree almost everywhere. -/
lemma ae_eq_of_procaPlaneWaveIntegral_eq_gaugeTransform (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3)}
    (hψ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L ψ k μ) μₘ)
    (hψ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L ψ k μ‖)
      μₘ)
    (hφ : ∀ μ, Integrable (fun k => procaMomentumSpacePotential L φ k μ) μₘ)
    (hφ₂ : ∀ μ, Integrable (fun k : MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖procaMomentumSpacePotential L φ k μ‖)
      μₘ)
    {χ : SpaceTime 3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (h : procaPlaneWaveIntegral ℏ L μₘ ψ = gaugeTransform χ (procaPlaneWaveIntegral ℏ L μₘ φ)) :
    ψ =ᵐ[μₘ] φ := by
  refine (toFieldStrength_procaPlaneWaveIntegral_inj L hm hℏ hψ hψ₂ hφ hφ₂).mp
    (funext fun x => ?_)
  rw [h, toFieldStrength_gaugeTransform _ _
    ((contDiff_procaPlaneWaveIntegral ℏ L _ hφ hφ₂).differentiable (by simp)) hχ]

variable (ℏ) in
/-- The field strength of the real Proca field of a state of the massive spin-one particle
transforms as a tensor field under the unitary action of the Poincaré cover. -/
lemma toFieldStrength_procaPlaneWaveIntegral_inducedUnitaryRepresentationSpinOne (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf₁ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₂ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ 2 * ‖f k‖) μₘ) (x : SpaceTime 3) :
    (procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) μₘ
        ⇑(ISL2C.inducedUnitaryRepresentationSpinOne ℏ c hm g f)).toFieldStrength x =
      SL2C.toLorentzGroup g.lorentz •
        (procaPlaneWaveIntegral ℏ (ISL2C.standardBoost c hm) μₘ ⇑f).toFieldStrength
          (g⁻¹ • x) := by
  have hL := ISL2C.measurable_coe_standardBoost (c := c) hm
  have hf := Lp.aestronglyMeasurable f
  have h₁ := ISL2C.integrable_pow_mul_norm_procaMomentumSpacePotential _ hm.ne' hL hf (n := 1) hf₂
  rw [procaPlaneWaveIntegral_congr_ae ℏ _ μₘ
    (ISL2C.coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm g f)]
  exact toFieldStrength_procaPlaneWaveIntegral_inducedRepresentation ℏ _ μₘ hm.ne' hL g
    (ISL2C.integrable_procaMomentumSpacePotential _ hm.ne' hL hf hf₁) (by simpa using h₁) x

/-- Two states of a massive particle of spin one have the same field strength of their real Proca
fields only if they are equal. -/
lemma toFieldStrength_procaPlaneWaveIntegral_coeFn_inj (hℏ : ℏ ≠ 0)
    (hL : Measurable fun p => (L p).1) {f f' : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ}
    (hf₁ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₃ : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ 3 * ‖f k‖) μₘ)
    (hf₁' : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f' k‖) μₘ)
    (hf₃' : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ ^ 3 * ‖f' k‖) μₘ) :
    (procaPlaneWaveIntegral ℏ L μₘ ⇑f).toFieldStrength =
      (procaPlaneWaveIntegral ℏ L μₘ ⇑f').toFieldStrength ↔ f = f' := by
  rw [toFieldStrength_procaPlaneWaveIntegral_inj L hm hℏ
    (ISL2C.integrable_procaMomentumSpacePotential L hm.ne' hL (Lp.aestronglyMeasurable f) hf₁)
    (ISL2C.integrable_pow_mul_norm_procaMomentumSpacePotential L hm.ne' hL
      (Lp.aestronglyMeasurable f) (n := 2) hf₃)
    (ISL2C.integrable_procaMomentumSpacePotential L hm.ne' hL (Lp.aestronglyMeasurable f') hf₁')
    (ISL2C.integrable_pow_mul_norm_procaMomentumSpacePotential L hm.ne' hL
      (Lp.aestronglyMeasurable f') (n := 2) hf₃'), Lp.ext_iff]

end MassiveOrbit

end Electromagnetism.ElectromagneticPotential
