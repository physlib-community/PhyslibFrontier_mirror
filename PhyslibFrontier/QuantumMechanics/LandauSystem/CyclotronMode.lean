/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.RaisingOperator
public import PhyslibFrontier.QFT.BosonicMode.Basic
/-!

# The cyclotron mode of a planar charged particle

## i. Overview

For positive charge times magnetic field, the cyclotron ladder operators define a
bosonic mode on the Schwartz subspace of the planar Hilbert space. Its inner product
is inherited from the space of square-integrable wavefunctions.

## ii. Key results

- `LandauSystem.cyclotronMode` realizes a bosonic mode on the Schwartz subspace.

## iii. Table of contents

- A. The cyclotron mode in the Hilbert space

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, ladder operators following (1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

variable (S : LandauSystem)

/-!

## A. The cyclotron mode in the Hilbert space

-/

/-- The bosonic mode describing cyclotron motion in a uniform field. -/
def cyclotronMode (h : 0 < S.charge * S.field) : BosonicMode (SchwartzSubmodule 2) where
  annihilation := (schwartzEquiv volume).conj S.loweringOperator.toLinearMap
  creation := (schwartzEquiv volume).conj S.raisingOperator.toLinearMap
  inner_annihilation_left' ψ φ := by
    obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective ψ
    obtain ⟨g, rfl⟩ := (schwartzEquiv volume).surjective φ
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_coe] using S.loweringOperator_inner f g
  commutation_relation' := by
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective ψ
    have hc := DFunLike.congr_fun (S.loweringOperator_commutation_raisingOperator h) f
    rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self] at hc
    simpa only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe,
      map_sub] using congrArg (schwartzEquiv volume) hc

lemma cyclotronMode_annihilation_apply (h : 0 < S.charge * S.field) (ψ : 𝓢(Space 2, ℂ)) :
    (S.cyclotronMode h).annihilation (schwartzEquiv volume ψ) =
      schwartzEquiv volume (S.loweringOperator ψ) := by
  simp [cyclotronMode, LinearEquiv.conj_apply_apply]

lemma cyclotronMode_creation_apply (h : 0 < S.charge * S.field) (ψ : 𝓢(Space 2, ℂ)) :
    (S.cyclotronMode h).creation (schwartzEquiv volume ψ) =
      schwartzEquiv volume (S.raisingOperator ψ) := by
  simp [cyclotronMode, LinearEquiv.conj_apply_apply]

end QuantumMechanics.LandauSystem
