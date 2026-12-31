/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
/-!

# Nontrivial analytic scattering amplitudes

## i. Overview

A scattering amplitude analytic in real parameters cannot vanish throughout an open
patch of its connected domain unless scattering is absent throughout that domain.

## ii. Key results

- `NontrivialAnalyticAmplitude.dense_ne_zero` : density of nonzero amplitudes.

## iii. Table of contents

- A. Analyticity and nontrivial scattering

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

open Filter Topology Set

/-!

## A. Analyticity and nontrivial scattering

-/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A complex scattering amplitude `A` is real analytic on an open connected region `U`
of scattering parameters and is nonzero somewhere in that region.
No regularity is imposed at the boundary, for example at a threshold. -/
structure NontrivialAnalyticAmplitude (U : Set X) (A : X → ℂ) : Prop where
  /-- The parameters can vary locally in every direction. -/
  isOpen : IsOpen U
  /-- The region consists of a single connected piece. -/
  isPreconnected : IsPreconnected U
  /-- Local real analyticity of the amplitude. -/
  analytic : AnalyticOnNhd ℝ A U
  /-- A transition with nonzero amplitude. -/
  exists_ne_zero : ∃ x ∈ U, A x ≠ 0

namespace NontrivialAnalyticAmplitude

variable {U : Set X} {A : X → ℂ} (hA : NontrivialAnalyticAmplitude U A)

include hA

/-- A nontrivial analytic scattering amplitude is nonzero on a dense set of parameters. -/
lemma dense_ne_zero : Dense {x : U | A x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro s hs hne
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hs
  obtain ⟨x, hx⟩ := hne
  by_contra h
  have hz : A =ᶠ[𝓝 (x : X)] 0 := by
    filter_upwards [hA.isOpen.mem_nhds x.property, ht.mem_nhds hx] with y hy hyt
    by_contra hne
    exact h ⟨⟨y, hy⟩, hyt, hne⟩
  obtain ⟨z, hzU, hn⟩ := hA.exists_ne_zero
  exact hn (hA.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hA.isPreconnected x.property hz hzU)

end NontrivialAnalyticAmplitude
