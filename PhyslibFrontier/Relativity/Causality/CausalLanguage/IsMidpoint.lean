/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.EqualDisplacements
/-!

# Midpoints in the causal language

## i. Overview

An event `m` is a midpoint of two events `p` and `q` if the displacements from `p` to `m` and
from `m` to `q` pass the causal test for equal displacements. So the causal order alone defines
midpoints, without a clock or a choice of units.

In Minkowski spacetime with at least two spatial dimensions, this test detects equal
displacements. So the events which pass it are the affine midpoints, and each pair of events has
exactly one.

## ii. Key results

- `realize_isMidpointFormula` : a first-order formula expresses the causal test for a midpoint.
- `map_isMidpoint_iff` : causal isomorphisms preserve the causal test for a midpoint.
- `isMidpoint_iff_eq_midpoint` : in at least two spatial dimensions the causal test for a
  midpoint detects the affine midpoint.
- `existsUnique_isMidpoint` : in at least two spatial dimensions any two events have exactly one
  midpoint.

## iii. Table of contents

- A. Midpoints in the causal language
- B. Midpoints in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime

/-!

## A. Midpoints in the causal language

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- The event `m` is a midpoint of the events `p` and `q`, in terms of the causal order alone.
The displacements from `p` to `m` and from `m` to `q` pass the causal test for equal
displacements. -/
def IsMidpoint (p m q : M) : Prop :=
  EqualDisplacements p m m q

lemma isMidpoint_iff {p m q : M} : IsMidpoint p m q ↔ EqualDisplacements p m m q := Iff.rfl

/-- The first-order test that the event `m` is a midpoint of the events `p` and `q`. -/
def isMidpointFormula {α : Type*} {n : ℕ} (p m q : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  equalDisplacementsFormula p m m q

@[simp]
lemma realize_isMidpointFormula {α : Type*} {n : ℕ} (p m q : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (isMidpointFormula p m q).Realize v xs ↔
      IsMidpoint (Sum.elim v xs p) (Sum.elim v xs m) (Sum.elim v xs q) := by
  simp [isMidpointFormula, isMidpoint_iff]

/-- Causal isomorphisms preserve the causal test for a midpoint. -/
@[simp]
lemma map_isMidpoint_iff (g : M ≃[Language.causal] N) {p m q : M} :
    IsMidpoint (g p) (g m) (g q) ↔ IsMidpoint p m q := by
  simp only [isMidpoint_iff, map_equalDisplacements_iff]

/-!

## B. Midpoints in Minkowski spacetime

-/

variable {d : ℕ} {p m q : SpaceTime (d + 2)}

/-- In at least two spatial dimensions an event passes the causal test for a midpoint of two
events exactly when the displacement from the first event to it equals the displacement from it
to the second event. -/
lemma isMidpoint_iff_add_eq_add : IsMidpoint p m q ↔ p + q = m + m := by
  rw [isMidpoint_iff, equalDisplacements_iff]
  constructor <;> intro h <;> linear_combination (norm := abel) h

/-- In at least two spatial dimensions the events which pass the causal test for a midpoint are
the affine midpoints. -/
lemma isMidpoint_iff_eq_midpoint : IsMidpoint p m q ↔ m = midpoint ℝ p q := by
  rw [isMidpoint_iff_add_eq_add, midpoint_eq_smul_add, invOf_eq_inv]
  constructor <;> intro h <;> rw [h] <;> module

/-- In at least two spatial dimensions any two events have exactly one midpoint in the causal
sense. -/
lemma existsUnique_isMidpoint (p q : SpaceTime (d + 2)) : ∃! m, IsMidpoint p m q :=
  ⟨midpoint ℝ p q, isMidpoint_iff_eq_midpoint.mpr rfl,
    fun _ hm => isMidpoint_iff_eq_midpoint.mp hm⟩

/-- In at least two spatial dimensions a midpoint of two events is also a midpoint when the two
events are interchanged. -/
lemma isMidpoint_comm : IsMidpoint p m q ↔ IsMidpoint q m p := by
  rw [isMidpoint_iff_add_eq_add, isMidpoint_iff_add_eq_add, add_comm p q]

end FirstOrder.Language.causal
