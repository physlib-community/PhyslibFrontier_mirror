/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.SurfaceEdge
/-!

# Row strings of the planar surface code

## i. Overview

Horizontal edges in one row, taken from the rough left boundary up to a chosen edge, form a
path on the lattice. As phase flips they are the start of a logical Z operator. A proper
prefix of the row ends at one vertex. The full row reaches the right boundary and ends at none.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.surfaceRowString` : a string along a row.
- `PauliGroup.CalderbankShorSteaneCode.surfaceRowString_castSucc_add_succ` : where the string ends.

## iii. Table of contents

- A. Strings
- B. Endpoint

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

/-- The horizontal edges in the given row of the planar surface code lattice, from the left
boundary up to and including the edge `stop`. -/
def surfaceRowString (row stop : Fin (n + 1)) : SurfaceEdge n → ZMod 2
  | .horizontal a b => if b = row ∧ a ≤ stop then 1 else 0
  | .vertical _ _ => 0

variable (row stop : Fin (n + 1))

lemma surfaceRowString_horizontal (a b : Fin (n + 1)) :
    surfaceRowString row stop (.horizontal a b) = if b = row ∧ a ≤ stop then 1 else 0 := rfl

lemma surfaceRowString_vertical (x b : Fin n) :
    surfaceRowString row stop (.vertical x b) = 0 := rfl

/-!

## B. Endpoint

-/

/-- A row string on the planar surface code lattice covers exactly one of the two horizontal
edges at a vertex when it ends there, and none or both of them at every other vertex. -/
lemma surfaceRowString_castSucc_add_succ (x : Fin n) (y : Fin (n + 1)) :
    surfaceRowString row stop (.horizontal x.castSucc y) +
      surfaceRowString row stop (.horizontal x.succ y) =
      if x.castSucc = stop ∧ y = row then 1 else 0 := by
  simp only [surfaceRowString_horizontal, Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> first | omega | decide

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
