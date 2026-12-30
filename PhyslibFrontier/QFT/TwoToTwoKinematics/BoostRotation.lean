/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.BoostRotation
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
/-!

# Continuation in the rapidity of a scattering process

## i. Overview

Acting on all four external momenta by a common boost and rotation gives an analytic
family on the complex mass shell. We study a scalar amplitude along this family, at a
fixed real rotation angle. If it is invariant for real rapidities near zero, it stays
constant throughout any connected domain of analyticity containing zero.

For a half turn this gives a criterion for invariance under simultaneous reversal of
all four momenta. This is not crossing between channels: a common Lorentz transformation
cannot change the Mandelstam invariants. The analyticity domain of the amplitude is a
hypothesis, not a consequence of analyticity of the momenta.

## ii. Key results

- `TwoToTwoKinematics.differentiable_momentum_boostRotation_smul` gives entire components.
- `TwoToTwoKinematics.eq_of_analyticOnNhd_boostRotation_smul` continues real invariance.
- `TwoToTwoKinematics.eq_of_momentum_eq_neg_of_analyticOnNhd_boostRotation_smul`
  specializes to total reversal.

## iii. Table of contents

- A. Analytic families of scattering momenta
- B. Scalar amplitudes

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector Filter Topology
open scoped Real

noncomputable section

/-!

## A. Analytic families of scattering momenta

-/

variable (Z : TwoToTwoKinematics ComplexVector)

/-- Each momentum component is entire along any entire choice of rapidity and angle. -/
lemma differentiable_momentum_boostRotation_smul {z w : ℂ → ℂ}
    (hz : Differentiable ℂ z) (hw : Differentiable ℂ w) (i : Fin 4) (μ : Fin 1 ⊕ Fin 3) :
    Differentiable ℂ fun t => ((boostRotation (z t) (w t) • Z).momentum i).val μ := by
  simp only [momentum_complexLorentzGroup_smul, boostRotation_apply, boostRotationLinearMap_val]
  cases μ with
  | inl => simp; fun_prop
  | inr j => fin_cases j <;> simp <;> fun_prop

/-- A half turn with a boost of rapidity `π * Complex.I` reverses every external momentum. -/
lemma momentum_boostRotation_pi_mul_I_pi_smul (i : Fin 4) :
    (boostRotation (π * Complex.I) π • Z).momentum i = -Z.momentum i := by
  rw [momentum_complexLorentzGroup_smul, boostRotation_pi_mul_I_pi_apply]

/-- A scattering configuration and its total reversal lie on an entire curve in the
same complex Lorentz orbit. -/
lemma exists_differentiable_of_momentum_eq_neg {W : TwoToTwoKinematics ComplexVector}
    (h : ∀ i, W.momentum i = -Z.momentum i) :
    ∃ γ : ℂ → TwoToTwoKinematics ComplexVector, γ 0 = Z ∧ γ 1 = W ∧
      (∀ t, γ t ∈ MulAction.orbit complexLorentzGroup Z) ∧
      ∀ i μ, Differentiable ℂ fun t => ((γ t).momentum i).val μ := by
  refine ⟨fun t => boostRotation (t * (π * Complex.I)) (t * π) • Z, ?_, ?_, ?_, ?_⟩
  · simp
  · apply TwoToTwoKinematics.ext
    funext i
    simp only [one_mul, momentum_boostRotation_pi_mul_I_pi_smul, h]
  · exact fun t => ⟨_, rfl⟩
  · exact differentiable_momentum_boostRotation_smul Z (by fun_prop) (by fun_prop)

/-- Total reversal can be reached on shell without changing any Mandelstam invariant. -/
lemma IsOnShell.exists_differentiable_of_momentum_eq_neg {c : SpeedOfLight} {m : Fin 4 → ℝ}
    {Z W : TwoToTwoKinematics ComplexVector} (hZ : Z.IsOnShell c m)
    (h : ∀ i, W.momentum i = -Z.momentum i) :
    ∃ γ : ℂ → TwoToTwoKinematics ComplexVector, γ 0 = Z ∧ γ 1 = W ∧
      (∀ t, (γ t).IsOnShell c m) ∧
      (∀ t i j, (γ t).mandelstam i j = Z.mandelstam i j) ∧
      ∀ i μ, Differentiable ℂ fun t => ((γ t).momentum i).val μ := by
  obtain ⟨γ, h₀, h₁, ho, hd⟩ := TwoToTwoKinematics.exists_differentiable_of_momentum_eq_neg Z h
  exact ⟨γ, h₀, h₁, fun t => hZ.of_mem_complexLorentzGroup_orbit (ho t),
    fun t => mandelstam_eq_of_mem_complexLorentzGroup_orbit Z (ho t), hd⟩

/-!

## B. Scalar amplitudes

-/

variable {Z} {A : TwoToTwoKinematics ComplexVector → ℂ} {U : Set ℂ}

/-- At fixed rotation angle, invariance of a scalar scattering amplitude under small real
boosts extends to any connected rapidity domain of analyticity containing zero. -/
lemma eq_of_analyticOnNhd_boostRotation_smul {θ : ℝ}
    (hU : IsPreconnected U) (h₀ : 0 ∈ U)
    (ha : AnalyticOnNhd ℂ (fun z => A (boostRotation z θ • Z)) U)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, A (boostRotation t θ • Z) = A Z)
    {z : ℂ} (hz : z ∈ U) : A (boostRotation z θ • Z) = A Z := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t ht => by simpa using ht)
  refine ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => A Z)
    analyticOnNhd_const hU h₀ (ht.frequently ?_) hz
  exact (hr.filter_mono nhdsWithin_le_nhds).frequently

/-- An amplitude invariant under a half turn with small real boosts is unchanged by total
momentum reversal if its rapidity domain connects zero to `π * Complex.I` analytically. -/
lemma eq_of_momentum_eq_neg_of_analyticOnNhd_boostRotation_smul
    {W : TwoToTwoKinematics ComplexVector} (h : ∀ i, W.momentum i = -Z.momentum i)
    (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hπ : (π : ℂ) * Complex.I ∈ U)
    (ha : AnalyticOnNhd ℂ (fun z => A (boostRotation z π • Z)) U)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, A (boostRotation t π • Z) = A Z) : A W = A Z := by
  have he : W = boostRotation (π * Complex.I) π • Z :=
    TwoToTwoKinematics.ext (funext fun i => by rw [h, momentum_boostRotation_pi_mul_I_pi_smul])
  rw [he]
  exact eq_of_analyticOnNhd_boostRotation_smul hU h₀ ha hr hπ

end

end TwoToTwoKinematics
