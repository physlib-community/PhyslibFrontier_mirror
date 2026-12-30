/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.Hamiltonian
/-!

# Gauge transformations of Landau wavefunctions

## i. Overview

Adding a gradient to the vector potential changes the wavefunction by a local phase.
We require temperate growth of the gauge function so the transformation acts on Schwartz
wavefunctions. The kinetic momenta transform covariantly on this domain.

## ii. Key results

- `GaugeTransformation.kineticMomentum_apply` gives gauge covariance of the kinetic momenta.
- `GaugeTransformation.hamiltonian_hasEigenvalue_iff` gives gauge invariance of the
  Schwartz point spectrum of the Landau Hamiltonian.

## iii. Table of contents

- A. Gauge transformations
- B. Covariance and eigenvalues
- C. Linear gauges

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, section 1.4,
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Constants Complex Module.End
open scoped SchwartzMap

/-!

## A. Gauge transformations

-/

/-- A change of vector potential by the gradient of a real gauge function. -/
structure GaugeTransformation (S T : LandauSystem) where
  /-- Gauge transformations preserve mass. -/
  mass_eq : S.mass = T.mass
  /-- Gauge transformations preserve charge. -/
  charge_eq : S.charge = T.charge
  /-- Gauge transformations preserve the magnetic field. -/
  field_eq : S.field = T.field
  /-- Scalar gauge function. -/
  gauge : Space 2 → ℝ
  /-- The gauge function and its derivatives grow at most polynomially. -/
  growth : gauge.HasTemperateGrowth
  /-- The gauge gradient is the change in vector potential. -/
  deriv_gauge : ∀ i x, ∂[i] gauge x = T.potential i x - S.potential i x

namespace GaugeTransformation

variable {S T : LandauSystem} (G : GaugeTransformation S T)

/-- Phase angle acquired by the charged wavefunction under a gauge transformation. -/
def angle : Space 2 → ℝ := fun x => S.charge / ℏ.val * G.gauge x

lemma angle_apply (x : Space 2) : G.angle x = S.charge / ℏ.val * G.gauge x := rfl

lemma angle_hasTemperateGrowth : G.angle.HasTemperateGrowth := by
  have hg := G.growth
  rw [funext G.angle_apply]
  fun_prop

lemma deriv_angle (i : Fin 2) (x : Space 2) :
    ∂[i] G.angle x = S.charge / ℏ.val * (T.potential i x - S.potential i x) := by
  have hd := (G.growth.1.differentiable (by simp) x).hasFDerivAt
  rw [← G.deriv_gauge, funext G.angle_apply, Space.deriv_eq,
    (hd.const_mul _).fderiv, Space.deriv_eq]
  rfl

/-- Multiplication of a Schwartz wavefunction by the local gauge phase. -/
def transform : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ ((fun x : ℝ => exp (x * I)) ∘ G.angle)

lemma transform_apply (ψ : 𝓢(Space 2, ℂ)) (x : Space 2) :
    G.transform ψ x = exp (G.angle x * I) * ψ x := by
  rw [transform, SchwartzMap.smulLeftCLM_apply_apply
    (Complex.hasTemperateGrowth_exp_mul_I.comp G.angle_hasTemperateGrowth)]
  rfl

lemma transform_ne_zero {ψ : 𝓢(Space 2, ℂ)} (hψ : ψ ≠ 0) : G.transform ψ ≠ 0 := by
  intro he
  apply hψ
  ext x
  have hx := G.transform_apply ψ x
  simpa [he, exp_ne_zero] using hx.symm

/-!

## B. Covariance and eigenvalues

-/

lemma deriv_transform (i : Fin 2) (ψ : 𝓢(Space 2, ℂ)) (x : Space 2) :
    ∂[i] (G.transform ψ) x = exp (G.angle x * I) *
      (∂[i] ψ x + ∂[i] G.angle x * I * ψ x) := by
  have hd := (G.angle_hasTemperateGrowth.1.differentiable (by simp) x).hasFDerivAt
  have hp := ((ofRealCLM.hasFDerivAt.comp x hd).mul_const I).cexp
  have hψ : DifferentiableAt ℝ ψ x := by fun_prop
  simp only [Function.comp_def, ofRealCLM_apply] at hp
  rw [funext (G.transform_apply ψ), Space.deriv_eq, (hp.fun_mul hψ.hasFDerivAt).fderiv]
  simp [Space.deriv_eq]
  ring

/-- Kinetic momentum transforms covariantly under a change of gauge. -/
lemma kineticMomentum_apply (i : Fin 2) (ψ : 𝓢(Space 2, ℂ)) :
    T.kineticMomentum i (G.transform ψ) = G.transform (S.kineticMomentum i ψ) := by
  ext x
  rw [LandauSystem.kineticMomentum_apply, G.deriv_transform, G.deriv_angle,
    G.transform_apply, G.transform_apply, LandauSystem.kineticMomentum_apply, ← G.charge_eq]
  push_cast
  have hn : (ℏ.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr ℏ_pos.ne'
  field_simp
  ring_nf
  simp [I_sq]
  ring


/-- The Landau Hamiltonian transforms covariantly under a change of gauge. -/
lemma hamiltonian_apply (ψ : 𝓢(Space 2, ℂ)) :
    T.hamiltonian (G.transform ψ) = G.transform (S.hamiltonian ψ) := by
  simp only [hamiltonian, sq, smul_apply, add_apply, mul_apply_eq_comp,
    G.kineticMomentum_apply, map_smul, map_add, G.mass_eq]

/-- Gauge transformation preserves each energy eigenstate's eigenvalue. -/
lemma hasEigenvector {E : ℂ} {ψ : 𝓢(Space 2, ℂ)}
    (he : HasEigenvector S.hamiltonian.toLinearMap E ψ) :
    HasEigenvector T.hamiltonian.toLinearMap E (G.transform ψ) := by
  refine ⟨mem_eigenspace_iff.mpr ?_, G.transform_ne_zero he.2⟩
  have hs : S.hamiltonian ψ = E • ψ := mem_eigenspace_iff.mp he.1
  exact (G.hamiltonian_apply ψ).trans (by rw [hs, map_smul])

/-- Every energy eigenvalue in the original gauge occurs in the transformed gauge. -/
lemma hasEigenvalue (G : GaugeTransformation S T) {E : ℂ}
    (he : HasEigenvalue S.hamiltonian.toLinearMap E) :
    HasEigenvalue T.hamiltonian.toLinearMap E := by
  obtain ⟨ψ, hψ⟩ := he.exists_hasEigenvector
  exact hasEigenvalue_of_hasEigenvector (G.hasEigenvector hψ)

/-- Reversing a gauge transformation negates the gauge function. -/
def symm : GaugeTransformation T S where
  mass_eq := G.mass_eq.symm
  charge_eq := G.charge_eq.symm
  field_eq := G.field_eq.symm
  gauge := -G.gauge
  growth := G.growth.neg
  deriv_gauge i x := by
    rw [Space.deriv_eq, fderiv_neg, neg_apply, ← Space.deriv_eq,
      G.deriv_gauge, neg_sub]

/-- Gauge transformations preserve the point spectrum of the Landau Hamiltonian
on Schwartz wavefunctions. -/
lemma hamiltonian_hasEigenvalue_iff (G : GaugeTransformation S T) (E : ℂ) :
    HasEigenvalue T.hamiltonian.toLinearMap E ↔ HasEigenvalue S.hamiltonian.toLinearMap E :=
  ⟨G.symm.hasEigenvalue, G.hasEigenvalue⟩

/-!

## C. Linear gauges

-/

variable (m q B s t : ℝ) (hm : 0 < m)

/-- The quadratic gauge function relating two members of the linear gauge family. -/
def betweenLinearGauges :
    GaugeTransformation (linearGauge m q B s hm) (linearGauge m q B t hm) where
  mass_eq := rfl
  charge_eq := rfl
  field_eq := rfl
  gauge x := (s - t) * B * (Space.coordCLM 0 x * Space.coordCLM 1 x)
  growth := by fun_prop
  deriv_gauge i x := by
    have hd := (((Space.coordCLM (0 : Fin 2)).hasFDerivAt (x := x)).fun_mul
      ((Space.coordCLM (1 : Fin 2)).hasFDerivAt (x := x))).const_mul ((s - t) * B)
    rw [Space.deriv_eq, hd.fderiv]
    fin_cases i <;> simp [linearGauge, Space.coordCLM_apply, Space.coord_apply,
      Space.basis_apply] <;> ring

end GaugeTransformation

end QuantumMechanics.LandauSystem
