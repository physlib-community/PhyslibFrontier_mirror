/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
/-!

# The Pauli group

## i. Overview

The basic errors on a register of qubits are the Pauli operators on its qubits. On the qubit `i`
these are the bit flip `pauliX i`, the phase flip `pauliZ i` and the operator
`pauliY i = imaginaryUnit * pauliX i * pauliZ i`, where `imaginaryUnit` is the phase that squares
to `-1`. Products of Pauli operators on different qubits, with one of the four powers of
`imaginaryUnit` as an overall phase, form the Pauli group of the register. Stabilizer codes are
built from commuting subgroups of the Pauli group.

Every element of the Pauli group can be written in exactly one way as a power of `imaginaryUnit`,
times bit flips `pauliX i` on some qubits, times phase flips `pauliZ i` on some qubits. The power
is `phaseExponent`, an integer modulo four. The bit strings `xPart` and `zPart` say on which
qubits a bit flip and a phase flip act. This file defines the Pauli group through this data.
Moving a phase flip past a bit flip on the same qubit gives a factor `-1`, and this fixes the
product.

Two elements of the Pauli group either commute or anticommute. A stabilizer code detects an
error through the operators of the code with which the error anticommutes.

## ii. Key results

- `PauliGroup` : the Pauli group of a register of qubits.
- `PauliGroup.imaginaryUnit` : the imaginary unit, as an element of the Pauli group.
- `PauliGroup.pauliX`, `PauliGroup.pauliY`, `PauliGroup.pauliZ` : the Pauli operators on a single
  qubit.
- `PauliGroup.commute_iff` : the condition for two elements to commute.
- `PauliGroup.commute_or_mul_eq_neg_mul` : two elements either commute or anticommute.
- `PauliGroup.mul_self_eq_one_or_neg_one` : every element squares to `1` or `-1`.
- `PauliGroup.pauliX_mul_pauliY`, `PauliGroup.pauliY_mul_pauliZ`, `PauliGroup.pauliZ_mul_pauliX` :
  the products of the Pauli operators on one qubit.

## iii. Table of contents

- A. The Pauli group
- B. Signs and phases
- C. Commutation
- D. The Pauli operators on a single qubit
  - D.1. Products on the same qubit
  - D.2. Commutation of operators on two qubits

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the Pauli group and
  stabilizer codes), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

/-- The Pauli group of a register of qubits labelled by `ι`. An element is a product of bit flips
and phase flips on the qubits, with the bit flips to the left of the phase flips, times an
overall phase that is a power of the imaginary unit. -/
@[ext]
structure PauliGroup (ι : Type*) where
  /-- The power of the imaginary unit in the overall phase, an integer modulo four. -/
  phaseExponent : ZMod 4
  /-- The bit string that is `1` on the qubits on which a bit flip acts. -/
  xPart : ι → ZMod 2
  /-- The bit string that is `1` on the qubits on which a phase flip acts. -/
  zPart : ι → ZMod 2

namespace PauliGroup

open Matrix

variable {ι : Type*}

/-!

## A. The Pauli group

-/

instance [Fintype ι] : DecidableEq (PauliGroup ι) :=
  fun _ _ => decidable_of_iff _ PauliGroup.ext_iff.symm

/-- The identity operator, with no bit flips, no phase flips and phase `1`. -/
instance : One (PauliGroup ι) := ⟨⟨0, 0, 0⟩⟩

/-- The product of operators. The phase flips of the first factor are moved past the bit flips of
the second, which gives a factor `-1` for every qubit on which both act. -/
instance [Fintype ι] : Mul (PauliGroup ι) :=
  ⟨fun p q => ⟨p.phaseExponent + q.phaseExponent + 2 * (p.zPart ⬝ᵥ q.xPart).cast,
    p.xPart + q.xPart, p.zPart + q.zPart⟩⟩

/-- The inverse operator. It has the inverse phase, and the same bit flips and phase flips taken
in the opposite order. -/
instance [Fintype ι] : Inv (PauliGroup ι) :=
  ⟨fun p => ⟨-p.phaseExponent + 2 * (p.zPart ⬝ᵥ p.xPart).cast, p.xPart, p.zPart⟩⟩

@[simp]
lemma one_phaseExponent : (1 : PauliGroup ι).phaseExponent = 0 := rfl

@[simp]
lemma one_xPart : (1 : PauliGroup ι).xPart = 0 := rfl

@[simp]
lemma one_zPart : (1 : PauliGroup ι).zPart = 0 := rfl

lemma mul_phaseExponent [Fintype ι] (p q : PauliGroup ι) : (p * q).phaseExponent =
    p.phaseExponent + q.phaseExponent + 2 * (p.zPart ⬝ᵥ q.xPart).cast := rfl

@[simp]
lemma mul_xPart [Fintype ι] (p q : PauliGroup ι) : (p * q).xPart = p.xPart + q.xPart := rfl

@[simp]
lemma mul_zPart [Fintype ι] (p q : PauliGroup ι) : (p * q).zPart = p.zPart + q.zPart := rfl

lemma inv_phaseExponent [Fintype ι] (p : PauliGroup ι) : p⁻¹.phaseExponent =
    -p.phaseExponent + 2 * (p.zPart ⬝ᵥ p.xPart).cast := rfl

@[simp]
lemma inv_xPart [Fintype ι] (p : PauliGroup ι) : p⁻¹.xPart = p.xPart := rfl

@[simp]
lemma inv_zPart [Fintype ι] (p : PauliGroup ι) : p⁻¹.zPart = p.zPart := rfl

instance [Fintype ι] : Group (PauliGroup ι) where
  mul_assoc p q r := by
    have h : ∀ a b : ZMod 2, (2 : ZMod 4) * (a + b).cast = 2 * a.cast + 2 * b.cast := by decide
    ext1
    · simp only [mul_phaseExponent, mul_xPart, mul_zPart, add_dotProduct, dotProduct_add, h]
      ring
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  one_mul p := by ext1 <;> simp [mul_phaseExponent]
  mul_one p := by ext1 <;> simp [mul_phaseExponent]
  inv_mul_cancel p := by
    have h : ∀ a : ZMod 2, (2 : ZMod 4) * a.cast + 2 * a.cast = 0 := by decide
    ext1
    · simp only [mul_phaseExponent, inv_phaseExponent, inv_zPart, one_phaseExponent]
      linear_combination h (p.zPart ⬝ᵥ p.xPart)
    · exact funext fun _ => CharTwo.add_self_eq_zero _
    · exact funext fun _ => CharTwo.add_self_eq_zero _

/-!

## B. Signs and phases

-/

/-- The operator with the opposite sign. -/
instance : Neg (PauliGroup ι) := ⟨fun p => ⟨p.phaseExponent + 2, p.xPart, p.zPart⟩⟩

lemma neg_phaseExponent (p : PauliGroup ι) : (-p).phaseExponent = p.phaseExponent + 2 := rfl

@[simp]
lemma neg_xPart (p : PauliGroup ι) : (-p).xPart = p.xPart := rfl

@[simp]
lemma neg_zPart (p : PauliGroup ι) : (-p).zPart = p.zPart := rfl

instance [Fintype ι] : HasDistribNeg (PauliGroup ι) where
  neg_neg p := by
    ext1
    · simp only [neg_phaseExponent, add_assoc]
      exact add_eq_left.mpr (by decide)
    · rfl
    · rfl
  neg_mul p q := by
    ext1
    · simp only [mul_phaseExponent, neg_phaseExponent, neg_zPart]
      ring
    · rfl
    · rfl
  mul_neg p q := by
    ext1
    · simp only [mul_phaseExponent, neg_phaseExponent, neg_xPart]
      ring
    · rfl
    · rfl

/-- An operator of the Pauli group is never equal to minus itself. -/
lemma neg_ne_self (p : PauliGroup ι) : -p ≠ p := fun h =>
  absurd (add_eq_left.mp (congrArg phaseExponent h)) (by decide)

/-- The imaginary unit, as an element of the Pauli group with no bit flips and no phase flips. -/
def imaginaryUnit : PauliGroup ι := ⟨1, 0, 0⟩

@[simp]
lemma imaginaryUnit_phaseExponent : (imaginaryUnit : PauliGroup ι).phaseExponent = 1 := rfl

@[simp]
lemma imaginaryUnit_xPart : (imaginaryUnit : PauliGroup ι).xPart = 0 := rfl

@[simp]
lemma imaginaryUnit_zPart : (imaginaryUnit : PauliGroup ι).zPart = 0 := rfl

/-- The phase `imaginaryUnit` squares to `-1`. -/
lemma imaginaryUnit_mul_self [Fintype ι] :
    (imaginaryUnit * imaginaryUnit : PauliGroup ι) = -1 := by
  ext1 <;> simp [mul_phaseExponent, neg_phaseExponent, one_add_one_eq_two]

/-- The phase `imaginaryUnit` commutes with every element of the Pauli group. -/
lemma commute_imaginaryUnit [Fintype ι] (p : PauliGroup ι) : Commute imaginaryUnit p := by
  ext1 <;> simp [mul_phaseExponent, add_comm]

/-!

## C. Commutation

-/

/-- Two elements of the Pauli group commute exactly when their Pauli operators anticommute on an
even number of qubits. -/
lemma commute_iff [Fintype ι] (p q : PauliGroup ι) :
    Commute p q ↔ p.zPart ⬝ᵥ q.xPart + p.xPart ⬝ᵥ q.zPart = 0 := by
  have h : ∀ (k l : ZMod 4) (a b : ZMod 2),
      k + l + 2 * a.cast = l + k + 2 * b.cast ↔ a + b = 0 := by decide
  rw [commute_iff_eq, PauliGroup.ext_iff, mul_phaseExponent, mul_phaseExponent, h,
    dotProduct_comm q.zPart]
  simp [add_comm]

/-- Two elements of the Pauli group anticommute exactly when their Pauli operators anticommute on
an odd number of qubits. -/
lemma mul_eq_neg_mul_iff [Fintype ι] (p q : PauliGroup ι) :
    p * q = -(q * p) ↔ p.zPart ⬝ᵥ q.xPart + p.xPart ⬝ᵥ q.zPart = 1 := by
  have h : ∀ (k l : ZMod 4) (a b : ZMod 2),
      k + l + 2 * a.cast = l + k + 2 * b.cast + 2 ↔ a + b = 1 := by decide
  rw [PauliGroup.ext_iff, neg_phaseExponent, mul_phaseExponent, mul_phaseExponent, h,
    dotProduct_comm q.zPart]
  simp [add_comm]

/-- Two elements of the Pauli group either commute or anticommute. -/
lemma commute_or_mul_eq_neg_mul [Fintype ι] (p q : PauliGroup ι) :
    Commute p q ∨ p * q = -(q * p) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [commute_iff, mul_eq_neg_mul_iff]
  exact h _

/-- Every element of the Pauli group squares to `1` or `-1`. -/
lemma mul_self_eq_one_or_neg_one [Fintype ι] (p : PauliGroup ι) : p * p = 1 ∨ p * p = -1 := by
  have h : ∀ (k : ZMod 4) (a : ZMod 2),
      k + k + 2 * a.cast = 0 ∨ k + k + 2 * a.cast = 0 + 2 := by decide
  have hx : p.xPart + p.xPart = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have hz : p.zPart + p.zPart = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  refine (h p.phaseExponent (p.zPart ⬝ᵥ p.xPart)).imp (fun hk => ?_) (fun hk => ?_)
  · exact PauliGroup.ext hk hx hz
  · exact PauliGroup.ext hk hx hz

/-!

## D. The Pauli operators on a single qubit

-/

/-- The Pauli operator `pauliX i` on the qubit `i`, which flips its bit. -/
def pauliX [DecidableEq ι] (i : ι) : PauliGroup ι := ⟨0, Pi.single i 1, 0⟩

/-- The Pauli operator `pauliZ i` on the qubit `i`, which flips its phase. -/
def pauliZ [DecidableEq ι] (i : ι) : PauliGroup ι := ⟨0, 0, Pi.single i 1⟩

/-- The Pauli operator `pauliY i = imaginaryUnit * pauliX i * pauliZ i` on the qubit `i`, which
flips both its bit and its phase. -/
def pauliY [DecidableEq ι] (i : ι) : PauliGroup ι := ⟨1, Pi.single i 1, Pi.single i 1⟩

@[simp]
lemma pauliX_phaseExponent [DecidableEq ι] (i : ι) : (pauliX i).phaseExponent = 0 := rfl

@[simp]
lemma pauliX_xPart [DecidableEq ι] (i : ι) : (pauliX i).xPart = Pi.single i 1 := rfl

@[simp]
lemma pauliX_zPart [DecidableEq ι] (i : ι) : (pauliX i).zPart = 0 := rfl

@[simp]
lemma pauliZ_phaseExponent [DecidableEq ι] (i : ι) : (pauliZ i).phaseExponent = 0 := rfl

@[simp]
lemma pauliZ_xPart [DecidableEq ι] (i : ι) : (pauliZ i).xPart = 0 := rfl

@[simp]
lemma pauliZ_zPart [DecidableEq ι] (i : ι) : (pauliZ i).zPart = Pi.single i 1 := rfl

@[simp]
lemma pauliY_phaseExponent [DecidableEq ι] (i : ι) : (pauliY i).phaseExponent = 1 := rfl

@[simp]
lemma pauliY_xPart [DecidableEq ι] (i : ι) : (pauliY i).xPart = Pi.single i 1 := rfl

@[simp]
lemma pauliY_zPart [DecidableEq ι] (i : ι) : (pauliY i).zPart = Pi.single i 1 := rfl

/-!

### D.1. Products on the same qubit

-/

/-- The Pauli operator `pauliY i` is the product `imaginaryUnit * pauliX i * pauliZ i`. -/
lemma pauliY_eq [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliY i = imaginaryUnit * pauliX i * pauliZ i := by
  ext1 <;> simp [mul_phaseExponent]

/-- A bit flip `pauliX i` applied twice is the identity. -/
@[simp]
lemma pauliX_mul_self [Fintype ι] [DecidableEq ι] (i : ι) : pauliX i * pauliX i = 1 := by
  ext1 <;> simp [mul_phaseExponent, ← Pi.single_add, CharTwo.add_self_eq_zero]

/-- The Pauli operator `pauliY i` squares to the identity. -/
@[simp]
lemma pauliY_mul_self [Fintype ι] [DecidableEq ι] (i : ι) : pauliY i * pauliY i = 1 := by
  ext1
  · simp only [mul_phaseExponent, pauliY_phaseExponent, pauliY_xPart, pauliY_zPart,
      single_dotProduct, Pi.single_eq_same, one_phaseExponent]
    decide
  · simp [← Pi.single_add, CharTwo.add_self_eq_zero]
  · simp [← Pi.single_add, CharTwo.add_self_eq_zero]

/-- A phase flip `pauliZ i` applied twice is the identity. -/
@[simp]
lemma pauliZ_mul_self [Fintype ι] [DecidableEq ι] (i : ι) : pauliZ i * pauliZ i = 1 := by
  ext1 <;> simp [mul_phaseExponent, ← Pi.single_add, CharTwo.add_self_eq_zero]

/-- The product of the Pauli operators `pauliX i` and `pauliY i` on the same qubit is
`imaginaryUnit * pauliZ i`. -/
lemma pauliX_mul_pauliY [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliX i * pauliY i = imaginaryUnit * pauliZ i := by
  ext1 <;> simp [mul_phaseExponent, ← Pi.single_add, CharTwo.add_self_eq_zero]

/-- The product of the Pauli operators `pauliY i` and `pauliZ i` on the same qubit is
`imaginaryUnit * pauliX i`. -/
lemma pauliY_mul_pauliZ [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliY i * pauliZ i = imaginaryUnit * pauliX i := by
  ext1 <;> simp [mul_phaseExponent, ← Pi.single_add, CharTwo.add_self_eq_zero]

/-- The product of the Pauli operators `pauliZ i` and `pauliX i` on the same qubit is
`imaginaryUnit * pauliY i`. -/
lemma pauliZ_mul_pauliX [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliZ i * pauliX i = imaginaryUnit * pauliY i := by
  ext1
  · simp only [mul_phaseExponent, pauliZ_phaseExponent, pauliX_phaseExponent, pauliZ_zPart,
      pauliX_xPart, single_dotProduct, Pi.single_eq_same, imaginaryUnit_phaseExponent,
      pauliY_phaseExponent, imaginaryUnit_zPart, zero_dotProduct]
    decide
  · simp
  · simp

/-- The Pauli operators `pauliX i` and `pauliY i` on the same qubit anticommute. -/
lemma pauliY_mul_pauliX [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliY i * pauliX i = -(pauliX i * pauliY i) := by
  simp [mul_eq_neg_mul_iff]

/-- The Pauli operators `pauliY i` and `pauliZ i` on the same qubit anticommute. -/
lemma pauliZ_mul_pauliY [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliZ i * pauliY i = -(pauliY i * pauliZ i) := by
  simp [mul_eq_neg_mul_iff]

/-- The Pauli operators `pauliZ i` and `pauliX i` on the same qubit anticommute. -/
lemma pauliX_mul_pauliZ [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliX i * pauliZ i = -(pauliZ i * pauliX i) := by
  simp [mul_eq_neg_mul_iff]

/-!

### D.2. Commutation of operators on two qubits

-/

/-- Bit flips `pauliX i` and `pauliX j` on any two qubits commute. -/
lemma commute_pauliX_pauliX [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (pauliX i) (pauliX j) := by
  simp [commute_iff]

/-- Phase flips `pauliZ i` and `pauliZ j` on any two qubits commute. -/
lemma commute_pauliZ_pauliZ [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (pauliZ i) (pauliZ j) := by
  simp [commute_iff]

/-- The Pauli operators `pauliY i` and `pauliY j` on any two qubits commute. -/
lemma commute_pauliY_pauliY [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (pauliY i) (pauliY j) := by
  simp [commute_iff, Pi.single_apply, eq_comm, CharTwo.add_self_eq_zero]

/-- The Pauli operators `pauliX i` and `pauliY j` on different qubits commute. -/
lemma commute_pauliX_pauliY [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    Commute (pauliX i) (pauliY j) := by
  simp [commute_iff, h]

/-- The Pauli operators `pauliX i` and `pauliZ j` on different qubits commute. -/
lemma commute_pauliX_pauliZ [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    Commute (pauliX i) (pauliZ j) := by
  simp [commute_iff, h]

/-- The Pauli operators `pauliY i` and `pauliZ j` on different qubits commute. -/
lemma commute_pauliY_pauliZ [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    Commute (pauliY i) (pauliZ j) := by
  simp [commute_iff, h]

end PauliGroup

end QuantumMechanics
