/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Kinematics.FieldStrength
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

## ii. Key results

- `ElectromagneticPotential.procaPlaneWaveIntegral` : the real Proca field of a massive spin-one
  wave function.
- `ElectromagneticPotential.procaPlaneWaveIntegral_inducedRepresentation` : it transforms as a
  four-vector field under Poincaré transformations.
- `ElectromagneticPotential.dAlembertian_procaPlaneWaveIntegral_apply` : each component solves
  the Klein–Gordon equation.
- `ElectromagneticPotential.sum_deriv_procaPlaneWaveIntegral_apply_eq_zero` : it satisfies the
  Lorenz condition.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral` : it solves the
  Proca equation.

## iii. Table of contents

- A. The real Proca field
- B. The Klein–Gordon equation and the Lorenz condition
- C. The Proca equation

## iv. References

* Wikipedia, Proca action, section "Equation". The Proca equation, and its split into the Lorenz
  condition and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Proca_action#Equation>. [ref: wikipedia_proca_action]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations. A massive field satisfies the Klein–Gordon
  equation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open SpaceTime Lorentz Lorentz.Vector LorentzGroup MeasureTheory MatrixGroups
open TensorSpecies.Tensor (toScalar)
open Lorentz.ISL2C (procaMomentumSpacePotential)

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

end Electromagnetism.ElectromagneticPotential
