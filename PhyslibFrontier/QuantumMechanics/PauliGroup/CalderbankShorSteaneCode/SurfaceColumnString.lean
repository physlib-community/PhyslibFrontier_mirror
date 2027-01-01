/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.SurfaceRowString
/-!

# Column strings of the planar surface code

## i. Overview

Horizontal edges stacked in one column, taken from the smooth bottom boundary up to a chosen
edge, form a path on the dual lattice, which crosses faces and not vertices. As bit flips they
are the start of a logical X operator. A column string is a row string with its two
coordinates exchanged.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.surfaceColumnString` : a string up a column.
- `PauliGroup.CalderbankShorSteaneCode.surfaceRowString_comp_transpose` : its row string.

## iii. Table of contents

- A. Strings
- B. Full columns

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section III.A and Figure 7,
  pp. 24–27, <https://arxiv.org/pdf/1302.3428#page=24>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

variable {n : ℕ}

/-!

## A. Strings

-/

/-- The horizontal edges in the given column of the planar surface code lattice, from the
bottom boundary up to and including the edge `stop`. -/
def surfaceColumnString (column stop : Fin (n + 1)) : SurfaceEdge n → ZMod 2
  | .horizontal a b => if a = column ∧ b ≤ stop then 1 else 0
  | .vertical _ _ => 0

variable (column stop : Fin (n + 1))

lemma surfaceColumnString_horizontal (a b : Fin (n + 1)) :
    surfaceColumnString column stop (.horizontal a b) = if a = column ∧ b ≤ stop then 1 else 0 :=
  rfl

/-- Exchanging the two coordinates of every edge of the planar surface code lattice turns a
row string into a column string. -/
lemma surfaceRowString_comp_transpose :
    surfaceRowString column stop ∘ SurfaceEdge.transpose n = surfaceColumnString column stop := by
  ext (_ | _) <;> rfl

/-!

## B. Full columns

-/

/-- A pattern with odd overlap with every full column of the planar surface code has weight at
least the number `n + 1` of qubits along each boundary. -/
lemma le_hammingNorm_of_surfaceColumnString_dotProduct_ne_zero {v : SurfaceEdge n → ZMod 2}
    (h : ∀ column, surfaceColumnString column (Fin.last n) ⬝ᵥ v ≠ 0) : n + 1 ≤ hammingNorm v := by
  refine (le_hammingNorm_of_surfaceRowString_dotProduct_ne_zero
    (v := v ∘ (SurfaceEdge.transpose n).symm) fun column => ?_).trans_eq
    (Finset.card_equiv (SurfaceEdge.transpose n).symm (by simp))
  rw [dotProduct_comp_equiv_symm, surfaceRowString_comp_transpose]
  exact h column

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
