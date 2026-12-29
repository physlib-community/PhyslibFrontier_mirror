/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinOne
public import PhyslibFrontier.Relativity.Poincare.ProcaMomentumSpacePotential.Basic
/-!

# The Proca field of the one-particle states of a massive spin-one particle

## i. Overview

The one-particle Hilbert space of a massive particle of spin one is the space of square
integrable wave functions on the positive-energy mass shell. The measure is the invariant measure
`d³p / (2 p⁰)`. The Poincaré cover acts on it by the unitary representation
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne`. The Proca field of a state is the plane-wave
integral of the momentum-space potential `Lorentz.ISL2C.procaMomentumSpacePotential` of its wave
function.

The Proca field of a state transforms as a four-vector field under this unitary action. The
states with finite moments are dense in the Hilbert space. Their Proca fields are smooth, solve
the Klein–Gordon equation and satisfy the Lorenz condition. So the states whose Proca fields are
smooth solutions of the Proca equation are dense.

## ii. Key results

- `Lorentz.ISL2C.planeWaveIntegral_procaMomentumSpacePotential_inducedUnitaryRepresentationSpinOne`:
  the Proca field of a state transforms as a four-vector field under the unitary action.
- `dense_contDiff_and_dAlembertian_and_sum_deriv_planeWaveIntegral_procaMomentumSpacePotential`:
  the states whose Proca fields are smooth solutions of the Proca equation are dense.

## iii. Table of contents

- A. The Proca field of a state

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations. A massive field satisfies the Klein–Gordon
  equation, and its little group is the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Proca action, section "Equation". The Proca equation splits into the Lorenz
  condition and the Klein–Gordon equation for each component.
  <https://en.wikipedia.org/wiki/Proca_action#Equation>. [ref: wikipedia_proca_action]

-/

@[expose] public section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MatrixGroups Lorentz.SL2C MeasureTheory
open scoped Lorentz.Vector ContDiff

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The Proca field of a state

-/

variable (L : StandardLorentzTransformation (restMomentum c m : Vector 3)) {ℏ : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

variable (ℏ) in
/-- The Proca field of a state of the massive spin-one particle transforms as a four-vector field
under the unitary action of the Poincaré cover. The mass `m` is positive and `ℏ` is the reduced
Planck constant. The standard Lorentz transformations are the boosts from rest `standardBoost`.
The Poincaré transformation `g` in `ISL(2, ℂ)` acts on the state `f`, whose wave function is
`⇑f`. Here `k` is the four-momentum on the orbit and `‖k‖` its Euclidean norm. The function
`‖k‖ * ‖f k‖` is integrable. Write `Λ` for `toLorentzGroup g.lorentz`.
The field of the transformed state at the event `x` is `Λ` applied to the old field at the event
`g⁻¹ • x`. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_inducedUnitaryRepresentationSpinOne
    (g : ISL2C) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf : Integrable (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ * ‖f k‖) μₘ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ μₘ (fun k => procaMomentumSpacePotential (standardBoost c hm)
        ⇑(inducedUnitaryRepresentationSpinOne ℏ c hm g f) k μ) x =
      ∑ ν, ((toLorentzGroup g.lorentz).1 μ ν : ℂ) * planeWaveIntegral ℏ μₘ
        (fun k => procaMomentumSpacePotential (standardBoost c hm) ⇑f k ν) (g⁻¹ • x) := by
  have h : (fun k => procaMomentumSpacePotential (standardBoost c hm)
      ⇑(inducedUnitaryRepresentationSpinOne ℏ c hm g f) k μ) =ᵐ[μₘ]
      fun k => procaMomentumSpacePotential (standardBoost c hm)
        (inducedRepresentation ℏ (standardBoost c hm) (spinOneRepresentation c hm.ne') g ⇑f) k μ :=
    (coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm g f).mono
      fun k hk => by simp only [procaMomentumSpacePotential_def, hk]
  rw [planeWaveIntegral_congr_ae ℏ _ h]
  exact planeWaveIntegral_procaMomentumSpacePotential_inducedRepresentation _ hm.ne' ℏ μₘ
    (measurable_coe_standardBoost hm) g (integrable_procaMomentumSpacePotential _ hm.ne'
      (measurable_coe_standardBoost hm) (Lp.aestronglyMeasurable f) hf) x μ

variable (ℏ) in
/-- The states of a massive particle of spin one whose Proca fields are smooth solutions of the
Proca equation are dense in its one-particle Hilbert space. The mass `m` is positive and `ℏ` is
the reduced Planck constant. The standard Lorentz transformations `L` are measurable. For these
states each component of the field is smooth and solves the Klein–Gordon equation with the mass
`m`. The field also satisfies the Lorenz condition. -/
lemma dense_contDiff_and_dAlembertian_and_sum_deriv_planeWaveIntegral_procaMomentumSpacePotential
    (hL : Measurable fun p => (L p).1) :
    Dense {f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ |
      (∀ μ, ContDiff ℝ ∞ (planeWaveIntegral ℏ μₘ fun k => procaMomentumSpacePotential L ⇑f k μ) ∧
        SpaceTime.dAlembertian
            (planeWaveIntegral ℏ μₘ fun k => procaMomentumSpacePotential L ⇑f k μ) =
          (-((m * c.val) ^ 2 / ℏ ^ 2)) •
            planeWaveIntegral ℏ μₘ fun k => procaMomentumSpacePotential L ⇑f k μ) ∧
      ∑ μ, SpaceTime.deriv μ
        (planeWaveIntegral ℏ μₘ fun k => procaMomentumSpacePotential L ⇑f k μ) = 0} := by
  refine (Lorentz.Vector.dense_setOf_forall_integrable_pow_mul_norm
    (E := EuclideanSpace ℂ (Fin 3))
    (causallyFollows_zero_of_mem_massShell (restMomentum_mem_massShell hm))
    fun r => (massiveOrbitMeasure_setOf_timeComponent_le_lt_top _ _ r).ne).mono fun f hf => ?_
  have hf' := Lp.aestronglyMeasurable f
  have hi (μ : Fin 1 ⊕ Fin 3) := integrable_procaMomentumSpacePotential L hm.ne' hL hf'
    (by simpa using hf 1) μ
  have h₁ (μ : Fin 1 ⊕ Fin 3) := integrable_pow_mul_norm_procaMomentumSpacePotential L hm.ne' hL hf'
    (n := 1) (hf 2) μ
  refine ⟨fun μ => ⟨contDiff_planeWaveIntegral_procaMomentumSpacePotential L hm.ne' ℏ μₘ hL hf'
    (fun n _ => hf (n + 1)) μ, dAlembertian_planeWaveIntegral_procaMomentumSpacePotential L ℏ μₘ μ
      (hi μ) (integrable_pow_mul_norm_procaMomentumSpacePotential L hm.ne' hL hf' (hf 3) μ)⟩,
    sum_deriv_planeWaveIntegral_procaMomentumSpacePotential_eq_zero L ℏ μₘ hi
      fun μ => by simpa using h₁ μ⟩

end Lorentz.ISL2C
