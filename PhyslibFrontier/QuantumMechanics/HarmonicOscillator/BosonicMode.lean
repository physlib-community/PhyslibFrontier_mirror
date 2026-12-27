/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.BosonicMode.Basic
public import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates
/-!

# The bosonic modes of the harmonic oscillator

## i. Overview

Each axis of a `d`-dimensional quantum harmonic oscillator is a bosonic mode. Its annihilation and
creation operators are the ladder operators of the oscillator, acting on the Schwartz functions.
The ground state of the oscillator is a vacuum of each of these modes.

## ii. Key results

- `HarmonicOscillator.bosonicMode` : the bosonic mode of the oscillator along one axis.
- `HarmonicOscillator.isVacuum_eigenstate_zero` : the ground state is its vacuum.

## iii. Table of contents

- A. The modes of the oscillator

## iv. References

* T. Jacobson, Introduction to Quantum Fields in Curved Spacetime and the Hawking Effect,
  Section 5.1 (a field mode as a harmonic oscillator),
  https://ar5iv.labs.arxiv.org/html/gr-qc/0308048#S5.SS1.
  [ref: jacobson2003_hawking]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.HarmonicOscillator

open MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped InnerProductSpace

variable {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)

/-!

## A. The modes of the oscillator

-/

/-- The bosonic mode of the harmonic oscillator along the `i`-th axis. Its annihilation and creation
operators are the lowering and raising operators on the Schwartz functions. -/
def bosonicMode : BosonicMode (SchwartzSubmodule d) where
  annihilation := (schwartzEquiv volume).conj (Q.loweringCLM i).toLinearMap
  creation := (schwartzEquiv volume).conj (Q.raisingCLM i).toLinearMap
  inner_annihilation_left' ψ φ := by
    obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective ψ
    obtain ⟨g, rfl⟩ := (schwartzEquiv volume).surjective φ
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_coe, Submodule.coe_inner] using Q.loweringCLM_inner i f g
  commutation_relation' := by
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective ψ
    have h := DFunLike.congr_fun (Q.lowering_commutation_raising i i) f
    rw [KroneckerDelta.eq_one_of_same, one_smul, Ring.lie_def] at h
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.id_apply] at h
    simpa only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe,
      map_sub] using congrArg (schwartzEquiv volume) h

lemma bosonicMode_annihilation :
    (Q.bosonicMode i).annihilation = (schwartzEquiv volume).conj (Q.loweringCLM i).toLinearMap :=
  rfl

lemma bosonicMode_creation :
    (Q.bosonicMode i).creation = (schwartzEquiv volume).conj (Q.raisingCLM i).toLinearMap := rfl

/-- The ground state of the harmonic oscillator is a vacuum of its mode along each axis. -/
lemma isVacuum_eigenstate_zero : (Q.bosonicMode i).IsVacuum (Q.eigenstate 0) where
  annihilation_eq_zero := by
    simp [bosonicMode_annihilation, eigenstate_eq, LinearEquiv.conj_apply_apply,
      lowering_eigenfunction_zero]
  norm_eq_one := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), Submodule.coe_inner, eigenstates_orthonormal,
      KroneckerDelta.eq_one_of_same]
    simp

end QuantumMechanics.HarmonicOscillator

end
