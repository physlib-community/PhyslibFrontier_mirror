/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
/-!

# Transmission amplitude of the KdV soliton

## i. Overview

The transmission amplitude compares the outgoing plane wave on the right with
unit incidence from the left. We use positive wave numbers for incidence from
the left and extend the formula to negative wave numbers by complex conjugation.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.norm_solitonTransmissionAmplitude` gives
  unit transmission for the single soliton.

## iii. Table of contents

- A. Transmission amplitude

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5.1](https://arxiv.org/pdf/1606.02946#page=25)
  for the scattering problem. [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

open Complex

/-!

## A. Transmission amplitude

-/

/-- Incident amplitude before normalisation of the Darboux transform of a plane wave
of wave number `p` for a KdV soliton of positive inverse width `k`. -/
def solitonIncidentAmplitude (k p : ℝ) : ℂ := p * I + k

/-- The transmission amplitude for a KdV soliton of positive inverse width `k`
at wave number `p`. -/
def solitonTransmissionAmplitude (k p : ℝ) : ℂ := (p * I - k) / (solitonIncidentAmplitude k p)

variable {k : ℝ} (p : ℝ)

lemma solitonIncidentAmplitude_eq (k : ℝ) : solitonIncidentAmplitude k p = p * I + k := rfl

lemma solitonIncidentAmplitude_ne_zero (hk : 0 < k) : solitonIncidentAmplitude k p ≠ 0 := by
  intro h
  exact hk.ne' (by simpa [solitonIncidentAmplitude_eq] using congrArg re h)

lemma solitonTransmissionAmplitude_eq (k : ℝ) :
    solitonTransmissionAmplitude k p = (p * I - k) / (solitonIncidentAmplitude k p) := rfl

/-- The KdV soliton transmits the entire incident wave intensity. -/
lemma norm_solitonTransmissionAmplitude (hk : 0 < k) :
    ‖solitonTransmissionAmplitude k p‖ = 1 := by
  have h : p * I - k = -star (solitonIncidentAmplitude k p) := by
    simp [solitonIncidentAmplitude_eq, sub_eq_add_neg, add_comm]
  rw [solitonTransmissionAmplitude_eq, norm_div, h, norm_neg, norm_star,
    div_self (norm_ne_zero_iff.mpr
    (solitonIncidentAmplitude_ne_zero p hk))]

/-- Reversing the wave number conjugates the KdV soliton transmission amplitude. -/
lemma solitonTransmissionAmplitude_neg (k : ℝ) :
    solitonTransmissionAmplitude k (-p) = star (solitonTransmissionAmplitude k p) := by
  simp [solitonTransmissionAmplitude_eq, solitonIncidentAmplitude_eq]

/-- The zero wave number value of the KdV soliton transmission amplitude is minus one. -/
lemma solitonTransmissionAmplitude_zero (hk : 0 < k) :
    solitonTransmissionAmplitude k 0 = -1 := by
  simp [solitonTransmissionAmplitude_eq, solitonIncidentAmplitude_eq, hk.ne']

end ClassicalMechanics.KortewegDeVries
