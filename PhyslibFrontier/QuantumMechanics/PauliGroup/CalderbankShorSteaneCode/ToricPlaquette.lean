/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.ToricStar
/-!

# Plaquette checks on a square torus

## i. Overview

An edge carries one qubit. We label it by a direction (`false` for horizontal,
`true` for vertical) and its starting vertex, orienting edges rightwards and upwards.
Coordinates wrap modulo the side length. A plaquette is labelled by its lower left vertex.
The X checks are stars of vertices and the Z checks are boundaries of plaquettes.
Incidences count modulo two, so on the one-site torus both checks vanish.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.toricPlaquette` : face check.
- `PauliGroup.CalderbankShorSteaneCode.toricPlaquette_dotProduct_toricStar` : even overlap.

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

/-- The binary Z check around a face of the square torus. -/
def toricPlaquette (p : ZMod n × ZMod n) : Bool × ZMod n × ZMod n → ZMod 2
  | (false, x, y) =>
    Pi.single (M := fun _ => ZMod 2) (x, y) 1 p + Pi.single (M := fun _ => ZMod 2) (x, y - 1) 1 p
  | (true, x, y) =>
    Pi.single (M := fun _ => ZMod 2) (x, y) 1 p + Pi.single (M := fun _ => ZMod 2) (x - 1, y) 1 p

lemma toricPlaquette_eq (x y : ZMod n) :
    toricPlaquette (x, y) = Pi.single (false, x, y) 1 + Pi.single (false, x, y + 1) 1 +
      (Pi.single (true, x, y) 1 + Pi.single (true, x + 1, y) 1) := by
  funext ⟨d, a, b⟩
  cases d <;> simp [toricPlaquette, Pi.single_apply, eq_sub_iff_add_eq, eq_comm]

/-!

## B. Local parity tests

-/

variable [NeZero n]

/-- A plaquette measures the parity of bit flips along its boundary. -/
lemma toricPlaquette_dotProduct (x y : ZMod n) (e : Bool × ZMod n × ZMod n → ZMod 2) :
    toricPlaquette (x, y) ⬝ᵥ e = e (false, x, y) + e (false, x, y + 1) +
      (e (true, x, y) + e (true, x + 1, y)) := by
  simp [toricPlaquette_eq, add_dotProduct]

/-- Every plaquette overlaps each star an even number of times. -/
lemma toricPlaquette_dotProduct_toricStar (p v : ZMod n × ZMod n) :
    toricPlaquette p ⬝ᵥ toricStar v = 0 := by
  obtain ⟨x, y⟩ := p
  rw [toricPlaquette_dotProduct]
  simp only [toricStar]
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  conv_lhs => lhs; rw [add_add_add_comm]
  exact h _

/-!

## C. Relations among checks

-/

lemma linearCombination_toricPlaquette_horizontal (c : ZMod n × ZMod n → ZMod 2) (x y : ZMod n) :
    Fintype.linearCombination (ZMod 2) toricPlaquette c (false, x, y) =
      c (x, y) + c (x, y - 1) := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply, toricPlaquette, mul_add,
    Finset.sum_add_distrib, Pi.single_apply]

lemma linearCombination_toricPlaquette_vertical (c : ZMod n × ZMod n → ZMod 2) (x y : ZMod n) :
    Fintype.linearCombination (ZMod 2) toricPlaquette c (true, x, y) = c (x, y) + c (x - 1, y) := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply, toricPlaquette, mul_add,
    Finset.sum_add_distrib, Pi.single_apply]

/-- A plaquette product is trivial exactly when all or none of the faces are selected. -/
lemma linearCombination_toricPlaquette_eq_zero_iff (c : ZMod n × ZMod n → ZMod 2) :
    Fintype.linearCombination (ZMod 2) toricPlaquette c = 0 ↔ ∀ p, c p = c (0, 0) := by
  rw [← linearCombination_toricStar_eq_zero_iff]
  constructor
  · intro hc
    funext ⟨d, x, y⟩
    cases d
    · simpa [linearCombination_toricPlaquette_vertical, linearCombination_toricStar_horizontal,
        add_comm] using congrFun hc (true, x + 1, y)
    · simpa [linearCombination_toricPlaquette_horizontal, linearCombination_toricStar_vertical,
        add_comm] using congrFun hc (false, x, y + 1)
  · intro hc
    funext ⟨d, x, y⟩
    cases d
    · simpa [linearCombination_toricPlaquette_horizontal, linearCombination_toricStar_vertical,
        add_comm] using congrFun hc (true, x, y - 1)
    · simpa [linearCombination_toricPlaquette_vertical, linearCombination_toricStar_horizontal,
        add_comm] using congrFun hc (false, x - 1, y)

variable (n)

/-- The only nonempty selection of plaquettes with trivial product is the full set. -/
lemma ker_linearCombination_toricPlaquette :
    LinearMap.ker (Fintype.linearCombination (ZMod 2) (toricPlaquette (n := n))) =
      Submodule.span (ZMod 2) {1} := by
  rw [← ker_linearCombination_toricStar]
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_ker, linearCombination_toricStar_eq_zero_iff,
    linearCombination_toricPlaquette_eq_zero_iff]

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
