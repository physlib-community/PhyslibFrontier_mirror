/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
/-!

# The Pauli group

## i. Overview

The Pauli group of a register of qubits describes the errors that can act on it. An element is a
product of bit flips and phase flips on the qubits, with one of the four powers of the imaginary
unit as an overall phase. Stabilizer codes are built from commuting subgroups of the Pauli group.

Every element can be written in exactly one way as a power of `imaginaryUnit`, times bit flips on
some qubits, times phase flips on some qubits. The power is `phaseExponent`, an integer modulo
four. The bit strings `xPart` and `zPart` say on which qubits a bit flip and a phase flip act.
This file defines the Pauli group through this data. Moving a phase flip past a bit flip on the
same qubit gives a factor `-1`, and this fixes the product.

Two elements of the Pauli group either commute or anticommute. A stabilizer code detects an
error through the operators of the code with which the error anticommutes.

## ii. Key results

- `PauliGroup` : the Pauli group of a register of qubits.
- `PauliGroup.noncommProd_xPart`, `PauliGroup.noncommProd_zPart` : the bit flips and the phase
  flips of a product of commuting operators add up.
- `PauliGroup.imaginaryUnit` : the imaginary unit, as an element of the Pauli group.
- `PauliGroup.commute_iff` : the condition for two elements to commute.
- `PauliGroup.commute_or_mul_eq_neg_mul` : two elements either commute or anticommute.
- `PauliGroup.mul_self_eq_one_or_neg_one` : every element squares to `1` or `-1`.

## iii. Table of contents

- A. The Pauli group
- B. Signs and phases
- C. Commutation

## iv. References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, Quantum error correction via codes
  over GF(4), IEEE Trans. Inf. Theory 44 (1998), 1369–1387, Section 2, equation (2) (the group of
  errors, with every element written uniquely as a power of the imaginary unit, times bit flips,
  times phase flips), <https://ar5iv.labs.arxiv.org/html/quant-ph/9608006#S2.E2>.
  [ref: calderbank_rains_shor_sloane_1998]
* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, Quantum error correction via codes
  over GF(4), IEEE Trans. Inf. Theory 44 (1998), 1369–1387, Section 2, equation (1) (the condition
  for two errors to commute), <https://ar5iv.labs.arxiv.org/html/quant-ph/9608006#S2.E1>.
  [ref: calderbank_rains_shor_sloane_1998]
* D. Gottesman, Stabilizer Codes and Quantum Error Correction, Ph.D. thesis, California Institute of
  Technology (1997), Section 3.2 (every element squares to `1` or `-1`, and any two elements commute
  or anticommute), <https://ar5iv.labs.arxiv.org/html/quant-ph/9705052#Ch3.S2>.
  [ref: gottesman_1997]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the Pauli group and
  stabilizer codes), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

/-- The Pauli group of a register of qubits labelled by `ι`. An element is a product of bit flips
and phase flips on the qubits, with the bit flips to the left of the phase flips, times an
overall phase that is a power of the imaginary unit. This way of writing the elements is taken from
Calderbank, Rains, Shor and Sloane (1998), Section 2, equation (2). -/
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

/-- The bit string `a` is obtained from `b` by the bit flips of an element of the Pauli group
exactly when `b` is obtained from `a` by them. -/
lemma eq_add_xPart_iff (p : PauliGroup ι) (a b : ι → ZMod 2) :
    a = b + p.xPart ↔ b = a + p.xPart := by
  constructor <;> rintro rfl <;> ext i <;> simp [add_assoc, CharTwo.add_self_eq_zero]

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

/-- The bit string of the bit flips of the `k`-th power of an operator is `k` times its own. -/
@[simp]
lemma pow_xPart [Fintype ι] (p : PauliGroup ι) (k : ℕ) : (p ^ k).xPart = k • p.xPart := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_xPart, ih, succ_nsmul]

/-- The bit string of the phase flips of the `k`-th power of an operator is `k` times its own. -/
@[simp]
lemma pow_zPart [Fintype ι] (p : PauliGroup ι) (k : ℕ) : (p ^ k).zPart = k • p.zPart := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_zPart, ih, succ_nsmul]

/-- The bit strings of the bit flips of commuting operators add up in their product. -/
@[simp]
lemma noncommProd_xPart [Fintype ι] {κ : Type*} (s : Finset κ) (f : κ → PauliGroup ι)
    (hf : (s : Set κ).Pairwise (Function.onFun Commute f)) :
    (s.noncommProd f hf).xPart = ∑ k ∈ s, (f k).xPart := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.noncommProd_cons, mul_xPart, ih, Finset.sum_cons]

/-- The bit strings of the phase flips of commuting operators add up in their product. -/
@[simp]
lemma noncommProd_zPart [Fintype ι] {κ : Type*} (s : Finset κ) (f : κ → PauliGroup ι)
    (hf : (s : Set κ).Pairwise (Function.onFun Commute f)) :
    (s.noncommProd f hf).zPart = ∑ k ∈ s, (f k).zPart := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.noncommProd_cons, mul_zPart, ih, Finset.sum_cons]

/-- The phase exponents of commuting operators add up in their product when the phase flips of each
factor meet the bit flips of every factor on an even number of qubits. -/
lemma noncommProd_phaseExponent [Fintype ι] {κ : Type*} (s : Finset κ) (f : κ → PauliGroup ι)
    (hf : (s : Set κ).Pairwise (Function.onFun Commute f))
    (h : ∀ k ∈ s, ∀ l ∈ s, (f k).zPart ⬝ᵥ (f l).xPart = 0) :
    (s.noncommProd f hf).phaseExponent = ∑ k ∈ s, (f k).phaseExponent := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have hs : (f a).zPart ⬝ᵥ ∑ l ∈ s, (f l).xPart = 0 := by
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun l hl => h.1 l (Finset.mem_cons_of_mem hl)
    rw [Finset.noncommProd_cons, mul_phaseExponent, noncommProd_xPart, hs,
      ih _ fun k hk l hl => h.2 k hk l (Finset.mem_cons_of_mem hl), Finset.sum_cons]
    simp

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

@[simp]
lemma imaginaryUnit_pow_phaseExponent [Fintype ι] (k : ℕ) :
    ((imaginaryUnit : PauliGroup ι) ^ k).phaseExponent = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, mul_phaseExponent, ih]

/-- The fourth power of the phase `imaginaryUnit` is the identity operator. -/
@[simp]
lemma imaginaryUnit_pow_four [Fintype ι] : (imaginaryUnit : PauliGroup ι) ^ 4 = 1 := by
  ext1
  · simp only [imaginaryUnit_pow_phaseExponent, one_phaseExponent]
    decide
  · simp
  · simp

/-- The phase `imaginaryUnit` has order four in the Pauli group. -/
lemma orderOf_imaginaryUnit [Fintype ι] : orderOf (imaginaryUnit : PauliGroup ι) = 4 := by
  refine orderOf_eq_prime_pow (n := 1) (hp := ⟨Nat.prime_two⟩) ?_ imaginaryUnit_pow_four
  intro h
  have h2 : ((imaginaryUnit : PauliGroup ι) ^ 2).phaseExponent = (1 : PauliGroup ι).phaseExponent :=
    congrArg phaseExponent h
  simp only [imaginaryUnit_pow_phaseExponent, one_phaseExponent] at h2
  exact absurd h2 (by decide)

/-- An element of the Pauli group is a power of `imaginaryUnit` exactly when it has no bit flips
and no phase flips. -/
lemma exists_imaginaryUnit_pow_iff [Fintype ι] (p : PauliGroup ι) :
    (∃ k : ℕ, p = imaginaryUnit ^ k) ↔ p.xPart = 0 ∧ p.zPart = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨hx, hz⟩
    refine ⟨p.phaseExponent.val, ?_⟩
    ext1
    · simp
    · simp [hx]
    · simp [hz]

/-- The elements of the Pauli group built from `imaginaryUnit` alone are exactly its powers, the
overall phases. -/
lemma mem_zpowers_imaginaryUnit_iff [Fintype ι] (p : PauliGroup ι) :
    p ∈ Subgroup.zpowers (imaginaryUnit : PauliGroup ι) ↔ ∃ k : ℕ, p = imaginaryUnit ^ k := by
  have hfin : IsOfFinOrder (imaginaryUnit : PauliGroup ι) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, imaginaryUnit_pow_four⟩
  rw [← hfin.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  simp only [eq_comm]

/-!

## C. Commutation

-/

/-- Two elements of the Pauli group commute exactly when their Pauli operators anticommute on an
even number of qubits (Calderbank, Rains, Shor and Sloane 1998, Section 2, equation (1)). -/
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

/-- Two elements of the Pauli group either commute or anticommute (Gottesman 1997, Section 3.2). -/
lemma commute_or_mul_eq_neg_mul [Fintype ι] (p q : PauliGroup ι) :
    Commute p q ∨ p * q = -(q * p) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [commute_iff, mul_eq_neg_mul_iff]
  exact h _

/-- Every element of the Pauli group squares to `1` or `-1` (Gottesman 1997, Section 3.2). -/
lemma mul_self_eq_one_or_neg_one [Fintype ι] (p : PauliGroup ι) : p * p = 1 ∨ p * p = -1 := by
  have h : ∀ (k : ZMod 4) (a : ZMod 2),
      k + k + 2 * a.cast = 0 ∨ k + k + 2 * a.cast = 0 + 2 := by decide
  have hx : p.xPart + p.xPart = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have hz : p.zPart + p.zPart = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  refine (h p.phaseExponent (p.zPart ⬝ᵥ p.xPart)).imp (fun hk => ?_) (fun hk => ?_)
  · exact PauliGroup.ext hk hx hz
  · exact PauliGroup.ext hk hx hz

end PauliGroup

end QuantumMechanics
