/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.LogicalBasis
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.ToricLoop
/-!

# Logical basis and distance of the square toric code

## i. Overview

The two pairs of crossing loops form a logical basis. A nontrivial logical
Pauli must overlap a loop with odd parity. Moving that loop across the torus
preserves the parity, so at least one qubit at every offset is affected.
This gives the distance for every positive side length.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.toricLogicalBasis` : the two encoded qubits.
- `PauliGroup.CalderbankShorSteaneCode.isNontrivialLogicalPauli_toric_iff` :
  the logical test by loop intersections.
- `PauliGroup.CalderbankShorSteaneCode.codeDistance_toric` : exact distance.

## iii. Table of contents

- A. Logical basis
- B. Moving the parity measurements
- C. Minimum weight

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, pp. 25–26,
  <https://arxiv.org/pdf/1302.3428#page=25>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

/-!

## A. Logical basis

-/

variable {n : ℕ} [NeZero n]

/-- Logical Pauli pairs on the torus indexed by the direction of the qubit edges.
The dual X loops have offset `t` and the primal Z loops have offset `u`. -/
def toricLogicalBasis (t u : ZMod n) : (toric n).LogicalBasis Bool where
  xPattern d := toricLoop d d t
  zPattern d := toricLoop d (!d) u
  xPattern_orthogonal d w hw :=
    (dotProduct_comm _ _).trans (toricLoop_dotProduct_of_mem_zChecks d t hw)
  zPattern_orthogonal d w hw :=
    (dotProduct_comm _ _).trans (toricLoop_dotProduct_of_mem_xChecks d u hw)
  pairing d b := toricLoop_dotProduct_toricLoop d b t u
  card_eq := by
    rw [finrank_toric_xChecks, finrank_toric_zChecks, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_prod, ZMod.card]
    have hn := Nat.mul_pos (NeZero.pos n) (NeZero.pos n)
    omega

variable (t u : ZMod n) (p : PauliGroup (Bool × ZMod n × ZMod n))

@[simp]
lemma toricLogicalBasis_xPattern (d : Bool) :
    (toricLogicalBasis t u).xPattern d = toricLoop d d t := rfl

@[simp]
lemma toricLogicalBasis_zPattern (d : Bool) :
    (toricLogicalBasis t u).zPattern d = toricLoop d (!d) u := rfl

/-- A toric Pauli is a nontrivial logical operator exactly when it has zero syndrome
and anticommutes with one of the four straight loops at the chosen offsets. -/
lemma isNontrivialLogicalPauli_toric_iff :
    (toric n).stabilizerGroup.IsNontrivialLogicalPauli p ↔
      (toric n).stabilizerGroup.syndrome p = 0 ∧
      ((∃ d, toricLoop d (!d) u ⬝ᵥ p.xPart ≠ 0) ∨ ∃ d, toricLoop d d t ⬝ᵥ p.zPart ≠ 0) :=
  (toricLogicalBasis t u).isNontrivialLogicalPauli_iff p

/-!

## B. Moving the parity measurements

-/

variable {p}

/-- Every nontrivial toric logical Pauli anticommutes with a whole family of parallel loops. -/
lemma exists_toricLoop_dotProduct_ne_zero_of_isNontrivialLogicalPauli
    (hp : (toric n).stabilizerGroup.IsNontrivialLogicalPauli p) :
    (∃ d, ∀ t : ZMod n, toricLoop d (!d) t ⬝ᵥ p.xPart ≠ 0) ∨
      ∃ d, ∀ t : ZMod n, toricLoop d d t ⬝ᵥ p.zPart ≠ 0 := by
  obtain ⟨hs, h⟩ := (isNontrivialLogicalPauli_toric_iff 0 0 p).mp hp
  rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact .inl ⟨d, fun t => (toricLoop_dotProduct_xPart_eq t 0 hs d).trans_ne hd⟩
  · exact .inr ⟨d, fun t => (toricLoop_dotProduct_zPart_eq t 0 hs d).trans_ne hd⟩

/-!

## C. Minimum weight

-/

/-- A nontrivial logical Pauli on the square torus has weight at least the side length. -/
lemma le_weight_of_isNontrivialLogicalPauli_toric
    (hp : (toric n).stabilizerGroup.IsNontrivialLogicalPauli p) : n ≤ p.weight := by
  rcases exists_toricLoop_dotProduct_ne_zero_of_isNontrivialLogicalPauli hp with
    ⟨d, hd⟩ | ⟨d, hd⟩
  · exact (le_hammingNorm_of_toricLoop_dotProduct_ne_zero hd).trans p.hammingNorm_xPart_le_weight
  · exact (le_hammingNorm_of_toricLoop_dotProduct_ne_zero hd).trans p.hammingNorm_zPart_le_weight

/-- The distance of the square toric code equals its side length. -/
lemma codeDistance_toric (n : ℕ) [NeZero n] :
    (toric n).stabilizerGroup.codeDistance = n := by
  refine le_antisymm (codeDistance_toric_le n) ?_
  rw [StabilizerGroup.le_codeDistance_iff]
  intro p hp
  exact_mod_cast le_weight_of_isNontrivialLogicalPauli_toric hp

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
