/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.IsMidpoint
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ChronologicalFuture
/-!

# Einstein simultaneity in the causal language

## i. Overview

An inertial observer sends a light signal at an event `o`. It is reflected at an event `x` and
returns to the observer at a later event `o'`. By Einstein's convention the reflection `x` is
simultaneous with the midpoint `m` of `o` and `o'` on the observer's worldline. We state this with
light signals, chronological futures and the causal test for a midpoint, without a clock.

In Minkowski spacetime with at least two spatial dimensions, that test detects the affine
midpoint. The displacement from the midpoint to the reflection is then Minkowski orthogonal to
the displacement from emission to reception, so the reflection lies in the observer's rest space.

## ii. Key results

- `realize_einsteinSimultaneousFormula` : a first-order formula expresses the causal test for
  Einstein simultaneity.
- `map_einsteinSimultaneous_iff` : causal isomorphisms preserve this causal test.
- `EinsteinSimultaneous.minkowskiProduct_sub_sub_eq_zero` : in at least two spatial dimensions
  the displacement from the midpoint of a light round trip to its reflection event is Minkowski
  orthogonal to the displacement from emission to reception.

## iii. Table of contents

- A. Einstein's convention
- B. Orthogonality in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime
open ContinuousLinearMap (map_add₂ map_sub₂ map_smul₂)

/-!

## A. Einstein's convention

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- A light signal sent at `o` is reflected at `x` and received at `o'`, and `m` passes the causal
test for a midpoint of emission and reception. By Einstein's convention the reflection `x` is
simultaneous with `m` for the observer who sends the signal. The reception is in the
chronological future of the emission, so the observer is not itself a light signal. -/
def EinsteinSimultaneous (o o' m x : M) : Prop :=
  o' ∈ chronologicalFuture o ∧ IsMidpoint o m o' ∧ x ∈ futureLightCone o ∧
    o' ∈ futureLightCone x

lemma einsteinSimultaneous_iff {o o' m x : M} : EinsteinSimultaneous o o' m x ↔
    o' ∈ chronologicalFuture o ∧ IsMidpoint o m o' ∧ x ∈ futureLightCone o ∧
      o' ∈ futureLightCone x := Iff.rfl

/-- The first-order test for Einstein simultaneity with a midpoint of a round trip of light. -/
def einsteinSimultaneousFormula {α : Type*} {n : ℕ} (o o' m x : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  chronologicalFutureFormula o o' ⊓ (isMidpointFormula o m o' ⊓
    (futureLightConeFormula o x ⊓ futureLightConeFormula x o'))

@[simp]
lemma realize_einsteinSimultaneousFormula {α : Type*} {n : ℕ} (o o' m x : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (einsteinSimultaneousFormula o o' m x).Realize v xs ↔
      EinsteinSimultaneous (Sum.elim v xs o) (Sum.elim v xs o') (Sum.elim v xs m)
        (Sum.elim v xs x) := by
  simp [einsteinSimultaneousFormula, einsteinSimultaneous_iff]

/-- Causal isomorphisms preserve the causal test for Einstein simultaneity. -/
@[simp]
lemma map_einsteinSimultaneous_iff (g : M ≃[Language.causal] N) {o o' m x : M} :
    EinsteinSimultaneous (g o) (g o') (g m) (g x) ↔ EinsteinSimultaneous o o' m x := by
  simp only [einsteinSimultaneous_iff, map_mem_chronologicalFuture_iff, map_isMidpoint_iff,
    map_mem_futureLightCone_iff]

/-!

## B. Orthogonality in Minkowski spacetime

-/

variable {d : ℕ} {o o' m x : SpaceTime (d + 2)}

/-- In at least two spatial dimensions the displacement from the midpoint of a light round trip
to its reflection event is Minkowski orthogonal to the displacement from emission to
reception. -/
lemma EinsteinSimultaneous.minkowskiProduct_sub_sub_eq_zero (h : EinsteinSimultaneous o o' m x) :
    ⟪x - m, o' - o⟫ₘ = 0 := by
  obtain ⟨-, hm, hx, hx'⟩ := einsteinSimultaneous_iff.mp h
  rw [futureLightCone_eq, mem_futureLightConeBoundary_iff] at hx hx'
  rw [isMidpoint_iff_add_eq_add] at hm
  have e1 : x - m = (1 / 2 : ℝ) • ((x - o) - (o' - x)) := by
    rw [show m = (1 / 2 : ℝ) • (o + o') by rw [hm]; module]
    module
  have e2 : o' - o = (x - o) + (o' - x) := by abel
  rw [e1, e2, map_smul₂, map_sub₂, map_add, map_add, hx.1, hx'.1, minkowskiProduct_symm (x - o)]
  simp

end FirstOrder.Language.causal
