/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Subgroup.Center
public import PhyslibFrontier.QuantumMechanics.PauliGroup.PauliOperator
/-!

# The centre of the Pauli group

## i. Overview

An element of the Pauli group that commutes with every Pauli operator acts on the register as an
overall phase, which has no physical effect. There are four such phases, the powers of
`imaginaryUnit`.

An element with a bit flip on some qubit fails to commute with the phase flip on that qubit. An
element with a phase flip on some qubit fails to commute with the bit flip on that qubit.

## ii. Key results

- `PauliGroup.mem_center_iff` : an element is in the centre exactly when it is a power of
  `imaginaryUnit`.
- `PauliGroup.center_eq_zpowers_imaginaryUnit` : the centre of the Pauli group consists of the
  four powers of `imaginaryUnit`.
- `PauliGroup.natCard_center` : the centre has four elements.

## iii. Table of contents

- A. The centre

## iv. References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, Quantum error correction via codes
  over GF(4), IEEE Trans. Inf. Theory 44 (1998), 1369–1387, Section 2 (the centre of the group of
  errors consists of the four overall phases),
  <https://ar5iv.labs.arxiv.org/html/quant-ph/9608006#S2>. [ref: calderbank_rains_shor_sloane_1998]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the Pauli group and
  stabilizer codes), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

namespace PauliGroup

variable {ι : Type*}

/-!

## A. The centre

-/

/-- An element of the Pauli group commutes with every element exactly when it is a power of
`imaginaryUnit`, an overall phase. -/
lemma mem_center_iff [Fintype ι] (p : PauliGroup ι) :
    p ∈ Subgroup.center (PauliGroup ι) ↔ ∃ k : ℕ, p = imaginaryUnit ^ k := by
  classical
  rw [Subgroup.mem_center_iff, exists_imaginaryUnit_pow_iff]
  constructor
  · intro h
    constructor
    · ext i
      have hc : Commute p (pauliZ i) := (h (pauliZ i)).symm
      simpa [commute_iff] using hc
    · ext i
      have hc : Commute p (pauliX i) := (h (pauliX i)).symm
      simpa [commute_iff] using hc
  · rintro ⟨hx, hz⟩ q
    exact (commute_iff q p).mpr (by simp [hx, hz])

/-- The elements of the Pauli group that commute with every Pauli operator are the overall phases
built from `imaginaryUnit` (Calderbank, Rains, Shor and Sloane 1998, Section 2). -/
lemma center_eq_zpowers_imaginaryUnit [Fintype ι] :
    Subgroup.center (PauliGroup ι) = Subgroup.zpowers (imaginaryUnit : PauliGroup ι) := by
  ext p
  rw [mem_center_iff, mem_zpowers_imaginaryUnit_iff]

/-- There are four elements of the Pauli group that commute with every Pauli operator, the four
overall phases. -/
lemma natCard_center [Fintype ι] : Nat.card (Subgroup.center (PauliGroup ι)) = 4 := by
  rw [center_eq_zpowers_imaginaryUnit, Nat.card_zpowers, orderOf_imaginaryUnit]

end PauliGroup

end QuantumMechanics
