/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.LogicalBasis
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.Surface.Basic
/-!

# Logical basis of the planar surface code

## i. Overview

A full column of bit flips and a full row of phase flips pass every check and cross on one
qubit, so they are a logical X and a logical Z for the encoded qubit. Any column and any row
will do. An undetected error acts on the encoded qubit exactly when it anticommutes with at least
one of the two.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.surfaceLogicalBasis` : logical X and Z strings.
- `PauliGroup.CalderbankShorSteaneCode.isNontrivialLogicalPauli_surface_iff` :
  the logical test by crossings with one column and one row.

## iii. Table of contents

- A. Logical basis

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section III.A and Figure 7,
  pp. 24–27, <https://arxiv.org/pdf/1302.3428#page=24>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

variable {n : ℕ}

/-!

## A. Logical basis

-/

/-- The logical Pauli pair of the planar surface code made of bit flips on a full column and
phase flips on a full row. -/
def surfaceLogicalBasis (column row : Fin (n + 1)) : (surface n).LogicalBasis Unit where
  xPattern _ := surfaceColumnString column (Fin.last n)
  zPattern _ := surfaceRowString row (Fin.last n)
  xPattern_orthogonal _ := ((syndrome_eq_zero_iff _ _).mp
    (syndrome_surfaceColumnString_last column)).1
  zPattern_orthogonal _ := ((syndrome_eq_zero_iff _ _).mp (syndrome_surfaceRowString_last row)).2
  pairing _ _ := by
    simp [dotProduct_comm (surfaceColumnString _ _), surfaceRowString_last_dotProduct,
      surfaceColumnString_horizontal, Fin.le_last]
  card_eq := by
    rw [finrank_surface_xChecks, finrank_surface_zChecks, Fintype.card_unit, SurfaceEdge.card_eq]
    ring

variable (column row : Fin (n + 1))

@[simp]
lemma surfaceLogicalBasis_xPattern (i : Unit) :
    (surfaceLogicalBasis column row).xPattern i = surfaceColumnString column (Fin.last n) := rfl

@[simp]
lemma surfaceLogicalBasis_zPattern (i : Unit) :
    (surfaceLogicalBasis column row).zPattern i = surfaceRowString row (Fin.last n) := rfl

/-- A Pauli error on the planar surface code is a nontrivial logical operator exactly when it
has zero syndrome and anticommutes with the phase flips on the chosen full row or the bit
flips on the chosen full column. -/
lemma isNontrivialLogicalPauli_surface_iff (p : PauliGroup (SurfaceEdge n)) :
    (surface n).stabilizerGroup.IsNontrivialLogicalPauli p ↔
      (surface n).stabilizerGroup.syndrome p = 0 ∧
      (surfaceRowString row (Fin.last n) ⬝ᵥ p.xPart ≠ 0 ∨
        surfaceColumnString column (Fin.last n) ⬝ᵥ p.zPart ≠ 0) := by
  simpa using (surfaceLogicalBasis column row).isNontrivialLogicalPauli_iff p

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
