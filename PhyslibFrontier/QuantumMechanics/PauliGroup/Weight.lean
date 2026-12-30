/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import PhyslibFrontier.QuantumMechanics.PauliGroup.Support
/-!

# The weight of an element of the Pauli group

## i. Overview

The weight of an element of the Pauli group is the number of qubits on which it acts
non-trivially. It measures the size of an error. An error of weight `t` disturbs `t` qubits of
the register.

The weight of a product is at most the sum of the weights of the factors. So the product of two
errors of weight at most `t` has weight at most `2 * t`. This is why a code whose logical
operators all have weight at least `2 * t + 1` can correct every error of weight at most `t`. The
smallest weight of a logical operator is the distance of the code.

## ii. Key results

- `PauliGroup.weight` : the number of qubits on which an element of the Pauli group acts
  non-trivially.
- `PauliGroup.weight_eq_zero_iff` : the elements of weight zero are the powers of `imaginaryUnit`.
- `PauliGroup.weight_mul_le` : the weight of a product is at most the sum of the weights.
- `PauliGroup.weight_mul_of_disjoint` : the weight of a product of elements with disjoint supports
  is the sum of the weights.
- `PauliGroup.weight_pauliX`, `PauliGroup.weight_pauliY`, `PauliGroup.weight_pauliZ` : the Pauli
  operators on a single qubit have weight one.

## iii. Table of contents

- A. The weight
- B. Signs, phases and inverses
- C. Products
- D. The Pauli operators on a single qubit

## iv. References

* D. Gottesman, Stabilizer Codes and Quantum Error Correction, Ph.D. thesis, California Institute of
  Technology (1997), Section 2.3 (the weight of an operator, and the distance `2 * t + 1` needed to
  correct `t` errors), <https://ar5iv.labs.arxiv.org/html/quant-ph/9705052#Ch2.S3>.
  [ref: gottesman_1997]
* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, Quantum error correction via codes
  over GF(4), IEEE Trans. Inf. Theory 44 (1998), 1369–1387, Section 2 (the weight in terms of the
  bit strings of the bit flips and the phase flips),
  <https://ar5iv.labs.arxiv.org/html/quant-ph/9608006#S2>. [ref: calderbank_rains_shor_sloane_1998]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the weight of a
  Pauli operator and the distance of a stabilizer code), <https://arxiv.org/pdf/1302.3428#page=8>.
  [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

namespace PauliGroup

variable {ι : Type*} [Fintype ι]

/-!

## A. The weight

-/

/-- The weight of an element of the Pauli group, the number of qubits on which it acts
non-trivially (Gottesman 1997, Section 2.3). -/
def weight (p : PauliGroup ι) : ℕ := p.support.card

/-- The weight of an element of the Pauli group is the number of qubits in its support. -/
lemma weight_eq_card_support (p : PauliGroup ι) : p.weight = p.support.card := rfl
/-- The number of bit flips cannot exceed the weight of a Pauli error. -/
lemma hammingNorm_xPart_le_weight (p : PauliGroup ι) : hammingNorm p.xPart ≤ p.weight := by
  apply Finset.card_le_card
  intro i hi
  rw [mem_support_iff]
  exact Or.inl (Finset.mem_filter.mp hi).2

/-- The weight of a pure bit-flip error counts its bit flips. -/
lemma weight_eq_hammingNorm_xPart_of_zPart_eq_zero {p : PauliGroup ι} (h : p.zPart = 0) :
    p.weight = hammingNorm p.xPart := by
  rw [weight_eq_card_support, hammingNorm]
  congr 1
  ext i
  simp [mem_support_iff, h]

/-- The number of phase flips cannot exceed the weight of a Pauli error. -/
lemma hammingNorm_zPart_le_weight (p : PauliGroup ι) : hammingNorm p.zPart ≤ p.weight := by
  apply Finset.card_le_card
  intro i hi
  rw [mem_support_iff]
  exact Or.inr (Finset.mem_filter.mp hi).2

/-- The weight of a pure phase-flip error counts its phase flips. -/
lemma weight_eq_hammingNorm_zPart_of_xPart_eq_zero {p : PauliGroup ι} (h : p.xPart = 0) :
    p.weight = hammingNorm p.zPart := by
  rw [weight_eq_card_support, hammingNorm]
  congr 1
  ext i
  simp [mem_support_iff, h]


/-- The weight of an element of the Pauli group is at most the number of qubits of the
register. -/
lemma weight_le_card (p : PauliGroup ι) : p.weight ≤ Fintype.card ι :=
  Finset.card_le_univ p.support

/-- The weight of an element of the Pauli group vanishes exactly when the element is a power of
`imaginaryUnit`. -/
lemma weight_eq_zero_iff (p : PauliGroup ι) :
    p.weight = 0 ↔ ∃ k : ℕ, p = imaginaryUnit ^ k := by
  rw [weight_eq_card_support, Finset.card_eq_zero, support_eq_empty_iff]

/-- The identity operator has weight zero. -/
@[simp]
lemma weight_one : (1 : PauliGroup ι).weight = 0 := by
  simp [weight_eq_card_support]

/-!

## B. Signs, phases and inverses

-/

/-- The phase `imaginaryUnit` has weight zero. -/
@[simp]
lemma weight_imaginaryUnit : (imaginaryUnit : PauliGroup ι).weight = 0 := by
  simp [weight_eq_card_support]

/-- Changing the sign of an element of the Pauli group does not change its weight. -/
@[simp]
lemma weight_neg (p : PauliGroup ι) : (-p).weight = p.weight := by
  simp [weight_eq_card_support]

/-- An element of the Pauli group and its inverse have the same weight. -/
@[simp]
lemma weight_inv (p : PauliGroup ι) : p⁻¹.weight = p.weight := by
  simp [weight_eq_card_support]

/-!

## C. Products

-/

/-- The weight of a product of two elements of the Pauli group is at most the sum of their
weights. -/
lemma weight_mul_le (p q : PauliGroup ι) : (p * q).weight ≤ p.weight + q.weight := by
  classical
  exact (Finset.card_le_card (support_mul_subset p q)).trans (Finset.card_union_le _ _)

/-- The weight of a product of two elements of the Pauli group does not depend on the order of
the factors. -/
lemma weight_mul_comm (p q : PauliGroup ι) : (p * q).weight = (q * p).weight := by
  rw [weight_eq_card_support, support_mul_comm, weight_eq_card_support]

/-- The weight of a product of two elements of the Pauli group with disjoint supports is the sum
of their weights. -/
lemma weight_mul_of_disjoint {p q : PauliGroup ι} (h : Disjoint p.support q.support) :
    (p * q).weight = p.weight + q.weight := by
  classical
  rw [weight_eq_card_support, support_mul_of_disjoint h, Finset.card_union_of_disjoint h,
    weight_eq_card_support, weight_eq_card_support]

/-- Multiplying an element of the Pauli group by another lowers its weight by at most the weight
of the other. -/
lemma weight_le_weight_mul_add (p q : PauliGroup ι) : p.weight ≤ (p * q).weight + q.weight := by
  simpa using weight_mul_le (p * q) q⁻¹

/-- Multiplying an element of the Pauli group by the phase `imaginaryUnit` does not change its
weight. -/
@[simp]
lemma weight_imaginaryUnit_mul (p : PauliGroup ι) : (imaginaryUnit * p).weight = p.weight := by
  simp [weight_eq_card_support]

/-- Conjugating an element of the Pauli group by another does not change its weight. -/
@[simp]
lemma weight_conj (p q : PauliGroup ι) : (q * p * q⁻¹).weight = p.weight := by
  simp [weight_eq_card_support]

/-!

## D. The Pauli operators on a single qubit

-/

/-- The bit flip `pauliX i` has weight one. -/
@[simp]
lemma weight_pauliX [DecidableEq ι] (i : ι) : (pauliX i).weight = 1 := by
  simp [weight_eq_card_support]

/-- The Pauli operator `pauliY i` has weight one. -/
@[simp]
lemma weight_pauliY [DecidableEq ι] (i : ι) : (pauliY i).weight = 1 := by
  simp [weight_eq_card_support]

/-- The phase flip `pauliZ i` has weight one. -/
@[simp]
lemma weight_pauliZ [DecidableEq ι] (i : ι) : (pauliZ i).weight = 1 := by
  simp [weight_eq_card_support]

end PauliGroup

end QuantumMechanics
