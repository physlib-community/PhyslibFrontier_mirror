/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.PauliOperator
/-!

# The support of an element of the Pauli group

## i. Overview

An error on a register of qubits usually disturbs only a few of them. The support of an element
of the Pauli group is the set of qubits on which it acts non-trivially. These are the qubits on
which it has a bit flip, a phase flip or both. The overall phase plays no role.

The support of a product lies in the union of the supports of the factors. Elements with disjoint
supports act on different qubits, so they commute. The Pauli operators `pauliX i`, `pauliY i` and
`pauliZ i` have support on the single qubit `i`.

## ii. Key results

- `PauliGroup.support` : the set of qubits on which an element of the Pauli group acts
  non-trivially.
- `PauliGroup.support_mul_subset` : the support of a product lies in the union of the supports.
- `PauliGroup.support_mul_of_disjoint` : the support of a product of elements with disjoint
  supports is the union of the supports.
- `PauliGroup.commute_of_disjoint_support` : elements with disjoint supports commute.
- `PauliGroup.support_pauliX`, `PauliGroup.support_pauliY`, `PauliGroup.support_pauliZ` : the
  supports of the Pauli operators on a single qubit.

## iii. Table of contents

- A. The support
- B. Signs, phases and inverses
- C. Products
- D. The Pauli operators on a single qubit

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the qubits on which
  a Pauli operator acts nontrivially), <https://arxiv.org/pdf/1302.3428#page=8>.
  [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

namespace PauliGroup

open Matrix

variable {ι : Type*} [Fintype ι]

/-!

## A. The support

-/

/-- The support of an element of the Pauli group, the set of qubits on which it acts
non-trivially. These are the qubits on which it has a bit flip, a phase flip or both. -/
def support (p : PauliGroup ι) : Finset ι := {i | p.xPart i ≠ 0 ∨ p.zPart i ≠ 0}

/-- A qubit is in the support of an element of the Pauli group exactly when the element has a bit
flip or a phase flip on it. -/
lemma mem_support_iff (p : PauliGroup ι) (i : ι) :
    i ∈ p.support ↔ p.xPart i ≠ 0 ∨ p.zPart i ≠ 0 := by
  simp [support]

/-- A qubit is outside the support of an element of the Pauli group exactly when the element has
neither a bit flip nor a phase flip on it. -/
lemma notMem_support_iff (p : PauliGroup ι) (i : ι) :
    i ∉ p.support ↔ p.xPart i = 0 ∧ p.zPart i = 0 := by
  simp [mem_support_iff]

/-- The support of an element of the Pauli group is empty exactly when the element is a power of
`imaginaryUnit`. -/
lemma support_eq_empty_iff (p : PauliGroup ι) :
    p.support = ∅ ↔ ∃ k : ℕ, p = imaginaryUnit ^ k := by
  rw [exists_imaginaryUnit_pow_iff]
  simp [Finset.eq_empty_iff_forall_notMem, notMem_support_iff, funext_iff, forall_and]

/-- The identity operator acts trivially on every qubit. -/
@[simp]
lemma support_one : (1 : PauliGroup ι).support = ∅ :=
  (support_eq_empty_iff 1).mpr ⟨0, rfl⟩

/-!

## B. Signs, phases and inverses

-/

/-- The phase `imaginaryUnit` acts trivially on every qubit. -/
@[simp]
lemma support_imaginaryUnit : (imaginaryUnit : PauliGroup ι).support = ∅ :=
  (support_eq_empty_iff imaginaryUnit).mpr ⟨1, (pow_one _).symm⟩

/-- Changing the sign of an element of the Pauli group does not change its support. -/
@[simp]
lemma support_neg (p : PauliGroup ι) : (-p).support = p.support := rfl

/-- An element of the Pauli group and its inverse have the same support. -/
@[simp]
lemma support_inv (p : PauliGroup ι) : p⁻¹.support = p.support := rfl

/-!

## C. Products

-/

/-- The support of a product of two elements of the Pauli group lies in the union of their
supports. -/
lemma support_mul_subset [DecidableEq ι] (p q : PauliGroup ι) :
    (p * q).support ⊆ p.support ∪ q.support := by
  intro i hi
  by_contra h
  rw [Finset.notMem_union, notMem_support_iff, notMem_support_iff] at h
  simp [mem_support_iff, h.1.1, h.1.2, h.2.1, h.2.2] at hi

/-- The support of a product of two elements of the Pauli group does not depend on the order of
the factors. -/
lemma support_mul_comm (p q : PauliGroup ι) : (p * q).support = (q * p).support := by
  ext i
  simp [mem_support_iff, add_comm]

/-- The support of a product of two elements of the Pauli group with disjoint supports is the
union of their supports. -/
lemma support_mul_of_disjoint [DecidableEq ι] {p q : PauliGroup ι}
    (h : Disjoint p.support q.support) : (p * q).support = p.support ∪ q.support := by
  refine (support_mul_subset p q).antisymm fun i hi => ?_
  rcases Finset.mem_union.mp hi with hp | hq
  · have hq := (notMem_support_iff q i).mp (Finset.disjoint_left.mp h hp)
    simpa [mem_support_iff, hq.1, hq.2] using hp
  · have hp := (notMem_support_iff p i).mp (Finset.disjoint_right.mp h hq)
    simpa [mem_support_iff, hp.1, hp.2] using hq

/-- Multiplying an element of the Pauli group by the phase `imaginaryUnit` does not change its
support. -/
@[simp]
lemma support_imaginaryUnit_mul (p : PauliGroup ι) : (imaginaryUnit * p).support = p.support := by
  ext i
  simp [mem_support_iff]

/-- Conjugating an element of the Pauli group by another does not change its support. -/
@[simp]
lemma support_conj (p q : PauliGroup ι) : (q * p * q⁻¹).support = p.support := by
  ext i
  simp [mem_support_iff, add_right_comm _ (p.xPart i), add_right_comm _ (p.zPart i),
    CharTwo.add_self_eq_zero]

/-- Two elements of the Pauli group that act non-trivially on different qubits commute. -/
lemma commute_of_disjoint_support {p q : PauliGroup ι} (h : Disjoint p.support q.support) :
    Commute p q := by
  have hzx : p.zPart ⬝ᵥ q.xPart = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i ∈ p.support
    · simp [((notMem_support_iff q i).mp (Finset.disjoint_left.mp h hi)).1]
    · simp [((notMem_support_iff p i).mp hi).2]
  have hxz : p.xPart ⬝ᵥ q.zPart = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i ∈ p.support
    · simp [((notMem_support_iff q i).mp (Finset.disjoint_left.mp h hi)).2]
    · simp [((notMem_support_iff p i).mp hi).1]
  rw [commute_iff, hzx, hxz, add_zero]

/-!

## D. The Pauli operators on a single qubit

-/

/-- The bit flip `pauliX i` acts non-trivially on the qubit `i` only. -/
@[simp]
lemma support_pauliX [DecidableEq ι] (i : ι) : (pauliX i).support = {i} := by
  ext j
  simp [mem_support_iff, Pi.single_apply]

/-- The Pauli operator `pauliY i` acts non-trivially on the qubit `i` only. -/
@[simp]
lemma support_pauliY [DecidableEq ι] (i : ι) : (pauliY i).support = {i} := by
  ext j
  simp [mem_support_iff, Pi.single_apply]

/-- The phase flip `pauliZ i` acts non-trivially on the qubit `i` only. -/
@[simp]
lemma support_pauliZ [DecidableEq ι] (i : ι) : (pauliZ i).support = {i} := by
  ext j
  simp [mem_support_iff, Pi.single_apply]

end PauliGroup

end QuantumMechanics
