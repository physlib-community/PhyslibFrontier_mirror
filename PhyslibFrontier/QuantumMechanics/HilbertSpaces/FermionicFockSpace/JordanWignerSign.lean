/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Defs
/-!

# Jordan–Wigner signs

## i. Overview

Exchanging two fermions changes the sign of the state. Operators that fill or empty a mode must
therefore carry a sign that depends on which other modes are occupied. The Jordan–Wigner
construction, introduced by Jordan and Wigner (1928), puts the modes in a fixed order. The sign of
mode `i` is `(-1)^n`, where `n` is the number of occupied modes before `i`.

Changing the occupation of a mode reverses the signs of all later modes and leaves the others
unchanged. This is why the operators of different modes anticommute.

## ii. Key results

- `FermionicFockSpace.jordanWignerSign` : the sign of a mode in a configuration of occupied modes.
- `FermionicFockSpace.jordanWignerSign_symmDiff_of_le` : changing the occupation of a mode does not
  affect the signs of that mode and of earlier modes.
- `FermionicFockSpace.jordanWignerSign_symmDiff_of_lt` : it reverses the sign of every later mode.

## iii. Table of contents

- A. The sign of a mode
- B. Signs after changing the occupation of a mode

## iv. References

* P. Jordan and E. Wigner, Über das Paulische Äquivalenzverbot, Z. Phys. 47 (1928), 631–651, the
  paper which introduced the Jordan–Wigner construction. https://doi.org/10.1007/BF01331938
  [ref: jordan_wigner_1928]
* Wikipedia contributors, Jordan–Wigner transformation, introduction (the construction was proposed
  by Jordan and Wigner in 1928).
  <https://en.wikipedia.org/wiki/Jordan%E2%80%93Wigner_transformation>.
  [ref: wikipedia_jordan_wigner_transformation]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.2 (the Jordan–Wigner construction),
  https://arxiv.org/pdf/math-ph/0511030#page=16. [ref: derezinski2006]
* Wikipedia contributors, Jordan–Wigner transformation, section Analogy between spins and fermions
  (the sign given by the number of occupied modes before a mode),
  <https://en.wikipedia.org/wiki/Jordan%E2%80%93Wigner_transformation#Analogy_between_spins_and_fermions>.
  [ref: wikipedia_jordan_wigner_transformation]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.FermionicFockSpace

open scoped symmDiff

variable {ι : Type*} [LinearOrder ι]

/-!

## A. The sign of a mode

-/

/-- The Jordan–Wigner sign `(-1)^n` of mode `i` in the configuration `S`, where `n` is the number of
occupied modes before `i`. It is the sign picked up when a fermion in this mode is moved past the
fermions in the earlier modes. The sign comes from the construction of Jordan and Wigner (1928). -/
def jordanWignerSign (i : ι) (S : Finset ι) : ℂ := (-1) ^ (S.filter (· < i)).card

lemma norm_jordanWignerSign (i : ι) (S : Finset ι) : ‖jordanWignerSign i S‖ = 1 := by
  simp [jordanWignerSign]

@[simp]
lemma conj_jordanWignerSign (i : ι) (S : Finset ι) :
    starRingEnd ℂ (jordanWignerSign i S) = jordanWignerSign i S := by
  simp [jordanWignerSign]

lemma jordanWignerSign_mul_self (i : ι) (S : Finset ι) :
    jordanWignerSign i S * jordanWignerSign i S = 1 := by
  simp [jordanWignerSign, ← mul_pow]

/-!

## B. Signs after changing the occupation of a mode

-/

/-- Changing the occupation of mode `j` does not affect the sign of a mode `i` at or before it. -/
lemma jordanWignerSign_symmDiff_of_le {i j : ι} (h : i ≤ j) (S : Finset ι) :
    jordanWignerSign i (S ∆ {j}) = jordanWignerSign i S := by
  have : (S ∆ {j}).filter (· < i) = S.filter (· < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    grind
  rw [jordanWignerSign, this, jordanWignerSign]

/-- Changing the occupation of mode `j` reverses the sign of every mode `i` after it. -/
lemma jordanWignerSign_symmDiff_of_lt {i j : ι} (h : j < i) (S : Finset ι) :
    jordanWignerSign i (S ∆ {j}) = -jordanWignerSign i S := by
  by_cases hj : j ∈ S
  · have : S.filter (· < i) = insert j ((S ∆ {j}).filter (· < i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      grind
    rw [jordanWignerSign, jordanWignerSign, this, Finset.card_insert_of_notMem (by
      simp [Finset.mem_symmDiff, hj])]
    ring
  · have : (S ∆ {j}).filter (· < i) = insert j (S.filter (· < i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      grind
    rw [jordanWignerSign, jordanWignerSign, this, Finset.card_insert_of_notMem (by simp [hj])]
    ring

end QuantumMechanics.FermionicFockSpace
