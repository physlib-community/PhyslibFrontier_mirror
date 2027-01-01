/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.CodeDistance
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.Surface.LogicalBasis
/-!

# Distance of the planar surface code

## i. Overview

A nontrivial logical error on the planar surface code anticommutes with the bit flips on a full
column or with the phase flips on a full row, for every choice of column and row. So its bit
flips have odd overlap with every full row, or its phase flips have odd overlap with every full
column, and either takes at least `n + 1` qubits. A full row attains this bound.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.le_weight_of_isNontrivialLogicalPauli_surface` :
  the lower bound on the weight of an undetected error that acts on the encoded qubit.
- `PauliGroup.CalderbankShorSteaneCode.codeDistance_surface` : the distance is `n + 1`.
- `PauliGroup.CalderbankShorSteaneCode.registerOperatorsOn_le_detectableErrors_surface` :
  arbitrary errors on at most `n` qubits are detected.

## iii. Table of contents

- A. Minimum weight

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section III.A and Figure 7,
  pp. 24–27, <https://arxiv.org/pdf/1302.3428#page=24>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

variable {n : ℕ}

/-!

## A. Minimum weight

-/

/-- A nontrivial logical Pauli error on the planar surface code acts on at least `n + 1` qubits,
the number of qubits along each boundary. -/
lemma le_weight_of_isNontrivialLogicalPauli_surface {p : PauliGroup (SurfaceEdge n)}
    (hp : (surface n).stabilizerGroup.IsNontrivialLogicalPauli p) : n + 1 ≤ p.weight := by
  have h : (∀ row, surfaceRowString row (Fin.last n) ⬝ᵥ p.xPart ≠ 0) ∨
      ∀ column, surfaceColumnString column (Fin.last n) ⬝ᵥ p.zPart ≠ 0 := by
    by_contra! h
    obtain ⟨⟨row, hr⟩, column, hc⟩ := h
    exact ((isNontrivialLogicalPauli_surface_iff column row p).mp hp).2.elim (· hr) (· hc)
  rcases h with h | h
  · exact (le_hammingNorm_of_surfaceRowString_dotProduct_ne_zero h).trans
      p.hammingNorm_xPart_le_weight
  · exact (le_hammingNorm_of_surfaceColumnString_dotProduct_ne_zero h).trans
      p.hammingNorm_zPart_le_weight

/-- The planar surface code with `n + 1` qubits along each boundary has distance `n + 1`. -/
lemma codeDistance_surface (n : ℕ) : (surface n).stabilizerGroup.codeDistance = n + 1 := by
  refine le_antisymm ?_ ?_
  · have h := ((surface n).le_codeDistance_iff _).mp le_rfl (surfaceRowString 0 (Fin.last n))
      (.inr ((isNontrivialLogicalPauli_surface_iff 0 0 _).mpr
        ⟨syndrome_surfaceRowString_last 0, .inr ?_⟩))
    · simpa [hammingNorm_surfaceRowString_last] using h
    · have := (surfaceLogicalBasis (n := n) 0 0).pairing () ()
      simp_all
  · rw [StabilizerGroup.le_codeDistance_iff]
    intro p hp
    exact_mod_cast le_weight_of_isNontrivialLogicalPauli_surface hp

/-- The planar surface code with `n + 1` qubits along each boundary detects arbitrary errors on
at most `n` qubits. -/
lemma registerOperatorsOn_le_detectableErrors_surface {T : Finset (SurfaceEdge n)}
    (hT : T.card ≤ n) :
    registerOperatorsOn T ≤ (surface n).stabilizerGroup.detectableErrors := by
  refine (surface n).stabilizerGroup.registerOperatorsOn_le_detectableErrors_of_card_lt_codeDistance
    ?_
  rw [codeDistance_surface]
  exact_mod_cast Nat.lt_succ_of_le hT

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
