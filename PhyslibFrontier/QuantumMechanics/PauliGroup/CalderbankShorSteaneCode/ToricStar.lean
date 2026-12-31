/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.Basic
/-!

# Star checks on a square torus

## i. Overview

An edge carries one qubit. We label it by a direction (`false` for horizontal,
`true` for vertical) and its starting vertex, orienting edges rightwards and upwards.
Coordinates wrap modulo the side length.
Each X check acts on the edges incident to one vertex.
Incidences count modulo two, so on the one-site torus the star vanishes.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.toricStar` : vertex check.

## iii. Table of contents

- A. Incidences
- B. Local parity tests
- C. Relations among checks

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, pp. 25–26,
  <https://arxiv.org/pdf/1302.3428#page=25>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

variable {n : ℕ}

/-!

## A. Incidences

-/

/-- The binary X check on edges incident to a vertex of the square torus. -/
def toricStar (v : ZMod n × ZMod n) : Bool × ZMod n × ZMod n → ZMod 2
  | (false, x, y) =>
    Pi.single (M := fun _ => ZMod 2) (x, y) 1 v + Pi.single (M := fun _ => ZMod 2) (x + 1, y) 1 v
  | (true, x, y) =>
    Pi.single (M := fun _ => ZMod 2) (x, y) 1 v + Pi.single (M := fun _ => ZMod 2) (x, y + 1) 1 v

lemma toricStar_eq (x y : ZMod n) :
    toricStar (x, y) = Pi.single (false, x, y) 1 + Pi.single (false, x - 1, y) 1 +
      (Pi.single (true, x, y) 1 + Pi.single (true, x, y - 1) 1) := by
  funext ⟨d, a, b⟩
  cases d <;> simp [toricStar, Pi.single_apply, eq_sub_iff_add_eq, eq_comm]

/-!

## B. Local parity tests

-/

variable [NeZero n]

/-- A star measures the parity of phase flips at its vertex. -/
lemma toricStar_dotProduct (x y : ZMod n) (e : Bool × ZMod n × ZMod n → ZMod 2) :
    toricStar (x, y) ⬝ᵥ e = e (false, x, y) + e (false, x - 1, y) +
      (e (true, x, y) + e (true, x, y - 1)) := by
  simp [toricStar_eq, add_dotProduct]

/-!

## C. Relations among checks

-/

lemma linearCombination_toricStar_horizontal (c : ZMod n × ZMod n → ZMod 2) (x y : ZMod n) :
    Fintype.linearCombination (ZMod 2) toricStar c (false, x, y) = c (x, y) + c (x + 1, y) := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply, toricStar, mul_add,
    Finset.sum_add_distrib, Pi.single_apply]

lemma linearCombination_toricStar_vertical (c : ZMod n × ZMod n → ZMod 2) (x y : ZMod n) :
    Fintype.linearCombination (ZMod 2) toricStar c (true, x, y) = c (x, y) + c (x, y + 1) := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply, toricStar, mul_add,
    Finset.sum_add_distrib, Pi.single_apply]

/-- A product of stars is trivial exactly when the selection is constant across the torus. -/
lemma linearCombination_toricStar_eq_zero_iff (c : ZMod n × ZMod n → ZMod 2) :
    Fintype.linearCombination (ZMod 2) toricStar c = 0 ↔ ∀ v, c v = c (0, 0) := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
  constructor
  · intro hc
    have hx (x y : ZMod n) : c (x + 1, y) = c (x, y) := by
      rw [← h, ← linearCombination_toricStar_horizontal, hc, Pi.zero_apply]
    have hy (x y : ZMod n) : c (x, y + 1) = c (x, y) := by
      rw [← h, ← linearCombination_toricStar_vertical, hc, Pi.zero_apply]
    rintro ⟨x, y⟩
    obtain ⟨i, rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective y
    induction i with
    | succ i ih => rw [Nat.cast_succ, hx, ih]
    | zero =>
      rw [Nat.cast_zero]
      induction j with
      | succ j ih => rw [Nat.cast_succ, hy, ih]
      | zero => rw [Nat.cast_zero]
  · intro hc
    funext ⟨d, x, y⟩
    cases d <;> simp only [linearCombination_toricStar_horizontal,
      linearCombination_toricStar_vertical, Pi.zero_apply, h, hc]

variable (n)

/-- The only nonempty selection of stars with trivial product is the full set. -/
lemma ker_linearCombination_toricStar :
    LinearMap.ker (Fintype.linearCombination (ZMod 2) (toricStar (n := n))) =
      Submodule.span (ZMod 2) {1} := by
  ext c
  rw [LinearMap.mem_ker, linearCombination_toricStar_eq_zero_iff, Submodule.mem_span_singleton]
  constructor
  · intro hc
    exact ⟨c (0, 0), funext fun v => by simp [hc v]⟩
  · rintro ⟨a, rfl⟩ v
    simp

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
