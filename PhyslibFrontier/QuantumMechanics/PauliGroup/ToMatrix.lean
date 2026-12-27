/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PhyslibFrontier.QuantumMechanics.PauliGroup.PauliOperator
/-!

# The matrix of an element of the Pauli group

## i. Overview

The basis states of a register of qubits are labelled by bit strings `b : ι → ZMod 2`, which give
the bit of every qubit. An element of the Pauli group sends a basis state to another basis state,
times a phase. Its phase flips give a factor `-1` for every qubit they act on whose bit is `1`.
Its bit flips then change the bits of the qubits they act on.

This file writes this action as a matrix with rows and columns labelled by bit strings. The
product of two elements of the Pauli group goes to the product of their matrices. Different
elements have different matrices, so nothing is lost by computing with matrices. The matrix of an
element is traceless unless it has no bit flips and no phase flips.

## ii. Key results

- `PauliGroup.toMatrix` : the matrix of an element of the Pauli group, as a group homomorphism
  into matrices.
- `PauliGroup.conjTranspose_toMatrix` : the conjugate transpose of the matrix is the matrix of the
  inverse.
- `PauliGroup.toMatrix_neg`, `PauliGroup.toMatrix_imaginaryUnit` : signs and phases of the Pauli
  group are signs and phases of the matrices.
- `PauliGroup.toMatrix_injective` : different elements have different matrices.
- `PauliGroup.trace_toMatrix` : the trace of the matrix of a Pauli operator vanishes unless it
  has no bit flips and no phase flips.

## iii. Table of contents

- A. The matrix
- B. Inverses, signs and phases
- C. The Pauli operators on a single qubit
- D. Different elements have different matrices
- E. The trace

## iv. References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, Quantum error correction via codes
  over GF(4), IEEE Trans. Inf. Theory 44 (1998), 1369–1387, Section 2, equation (2) (the action of
  the bit flips and the phase flips on the basis states),
  <https://ar5iv.labs.arxiv.org/html/quant-ph/9608006#S2.E2>.
  [ref: calderbank_rains_shor_sloane_1998]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the Pauli group),
  <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

namespace PauliGroup

open Matrix Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!

## A. The matrix

-/

/-- The matrix of an element of the Pauli group in the basis of bit strings. The column of the bit
string `b` has one nonzero entry. It sits in the row obtained from `b` by the bit flips, and it is
the overall phase times a sign `-1` for every phase flip on a qubit whose bit is `1`. -/
noncomputable def toMatrix : PauliGroup ι →* Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ where
  toFun p := Matrix.of fun a b =>
    if a = b + p.xPart then I ^ p.phaseExponent.val * (-1) ^ (p.zPart ⬝ᵥ b).val else 0
  map_one' := by
    ext a b
    simp [Matrix.one_apply]
  map_mul' p q := by
    have hI (k l : ZMod 4) : I ^ (k + l).val = I ^ k.val * I ^ l.val := by
      rw [ZMod.val_add, ← I_pow_eq_pow_mod, pow_add]
    have hsign (c d : ZMod 2) : (-1 : ℂ) ^ (c + d).val = (-1) ^ c.val * (-1) ^ d.val := by
      rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
    have htwo (c : ZMod 2) : I ^ (2 * c.cast : ZMod 4).val = (-1) ^ c.val := by
      have h : ∀ c : ZMod 2, (2 * c.cast : ZMod 4).val = 2 * c.val := by decide
      rw [h, pow_mul, I_sq]
    ext a c
    rw [Matrix.mul_apply, Finset.sum_eq_single (c + q.xPart)]
    · simp only [Matrix.of_apply, mul_phaseExponent, mul_xPart, mul_zPart, add_dotProduct,
        dotProduct_add, hI, htwo, hsign, ite_true, add_assoc, add_comm q.xPart]
      split_ifs <;> ring
    · intro b _ hb
      simp [hb]
    · simp

/-- The entries of the matrix of an element of the Pauli group, in terms of its overall phase, bit
flips and phase flips. -/
lemma toMatrix_apply (p : PauliGroup ι) (a b : ι → ZMod 2) :
    toMatrix p a b =
      if a = b + p.xPart then I ^ p.phaseExponent.val * (-1) ^ (p.zPart ⬝ᵥ b).val else 0 := rfl

/-!

## B. Inverses, signs and phases

-/

/-- The conjugate transpose of the matrix of an element of the Pauli group is the matrix of its
inverse. -/
lemma conjTranspose_toMatrix (p : PauliGroup ι) : (toMatrix p)ᴴ = toMatrix p⁻¹ := by
  have hphase (k : ZMod 4) (c d : ZMod 2) : star (I ^ k.val * (-1) ^ (c + d).val) =
      I ^ (-k + 2 * d.cast).val * (-1) ^ c.val := by
    have h : ∀ (k : ZMod 4) (c d : ZMod 2), (3 * (k.val + 2 * (c + d).val)) % 4 =
        ((-k + 2 * d.cast).val + 2 * c.val) % 4 := by decide
    have hstar : star I = I ^ 3 := conj_I.trans I_pow_three.symm
    rw [← I_sq, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, star_pow, hstar, ← pow_mul,
      I_pow_eq_pow_mod, h, ← I_pow_eq_pow_mod]
  ext a b
  rw [conjTranspose_apply, toMatrix_apply, toMatrix_apply]
  simp only [eq_add_xPart_iff p b a, inv_xPart, inv_zPart, inv_phaseExponent]
  split_ifs with h
  · rw [h, dotProduct_add, hphase]
  · exact star_zero ℂ

/-- The matrix of the phase `imaginaryUnit` is the imaginary unit times the identity matrix. -/
@[simp]
lemma toMatrix_imaginaryUnit :
    toMatrix (imaginaryUnit : PauliGroup ι) = I • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  ext a b
  simp [toMatrix_apply, Matrix.one_apply, ZMod.val_one'']

/-- Changing the sign of an element of the Pauli group changes the sign of its matrix. -/
@[simp]
lemma toMatrix_neg (p : PauliGroup ι) : toMatrix (-p) = -toMatrix p := by
  rw [← neg_one_mul, ← imaginaryUnit_mul_self, map_mul, map_mul, toMatrix_imaginaryUnit]
  simp [smul_smul]

/-!

## C. The Pauli operators on a single qubit

-/

/-- The matrix of the bit flip `pauliX i` has an entry `1` between any two bit strings that differ
exactly in the bit of the qubit `i`. -/
lemma toMatrix_pauliX_apply (i : ι) (a b : ι → ZMod 2) :
    toMatrix (pauliX i) a b = if a = b + Pi.single i 1 then 1 else 0 := by
  simp [toMatrix_apply]

/-- The matrix of `pauliY i` connects bit strings that differ exactly in the bit of the qubit `i`.
The entry in the column `b` is the imaginary unit, times a sign `-1` if the qubit `i` has the bit
`1` in `b`. -/
lemma toMatrix_pauliY_apply (i : ι) (a b : ι → ZMod 2) :
    toMatrix (pauliY i) a b = if a = b + Pi.single i 1 then I * (-1) ^ (b i).val else 0 := by
  simp [toMatrix_apply, ZMod.val_one'']

/-- The matrix of the phase flip `pauliZ i` is diagonal, with an entry `-1` on the bit strings in
which the qubit `i` has the bit `1`. -/
lemma toMatrix_pauliZ_apply (i : ι) (a b : ι → ZMod 2) :
    toMatrix (pauliZ i) a b = if a = b then (-1) ^ (b i).val else 0 := by
  simp [toMatrix_apply]

/-!

## D. Different elements have different matrices

-/

/-- Elements of the Pauli group with the same matrix are equal. -/
lemma toMatrix_injective :
    Function.Injective (toMatrix : PauliGroup ι →* Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  refine (injective_iff_map_eq_one _).mpr fun p hp => ?_
  have hzero {n : ℕ} [NeZero n] (c : ZMod n) (h : n ∣ c.val) : c = 0 :=
    (ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt h c.val_lt)
  have hentry (a b : ι → ZMod 2) := congrFun (congrFun hp a) b
  simp only [toMatrix_apply, Matrix.one_apply] at hentry
  have hx : p.xPart = 0 := by
    by_contra h
    simpa [Ne.symm h] using hentry 0 0
  have hk : p.phaseExponent = 0 := by
    have h := hentry 0 0
    simp only [hx, add_zero, ite_true, dotProduct_zero, ZMod.val_zero, pow_zero, mul_one] at h
    exact hzero _ ((isPrimitiveRoot_I.pow_eq_one_iff_dvd _).mp h)
  refine PauliGroup.ext hk hx (funext fun i => ?_)
  have h := hentry (Pi.single i 1) (Pi.single i 1)
  simp only [hx, hk, add_zero, ite_true, dotProduct_single, mul_one, ZMod.val_zero, pow_zero,
    one_mul] at h
  exact hzero _ ((neg_one_pow_eq_one_iff_even (by norm_num)).mp h).two_dvd

/-!

## E. The trace

-/

/-- A Pauli operator with bit flips on some qubit has a traceless matrix. -/
lemma trace_toMatrix_eq_zero_of_xPart_ne_zero {p : PauliGroup ι} (hx : p.xPart ≠ 0) :
    (toMatrix p).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [Matrix.diag_apply, toMatrix_apply, ite_eq_right_iff]
  intro h
  exact absurd (add_left_cancel (by simpa using h.symm : b + p.xPart = b + 0)) hx

/-- A Pauli operator with phase flips on some qubit has a traceless matrix. -/
lemma trace_toMatrix_eq_zero_of_zPart_ne_zero {p : PauliGroup ι} (hz : p.zPart ≠ 0) :
    (toMatrix p).trace = 0 := by
  by_cases hx : p.xPart = 0
  · obtain ⟨i, hi⟩ : ∃ i : ι, p.zPart i ≠ 0 := Function.ne_iff.mp hz
    have hi1 : p.zPart i = 1 := by
      have h : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact h _ hi
    have hflip (b : ι → ZMod 2) :
        toMatrix p (b + Pi.single i 1) (b + Pi.single i 1) = -toMatrix p b b := by
      simp only [toMatrix_apply, hx, add_zero, ite_true, dotProduct_add, dotProduct_single,
        mul_one, hi1, ← mul_neg]
      congr 1
      have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases hc (p.zPart ⬝ᵥ b) with h0 | h1
      · rw [h0]
        simp [show (1 : ZMod 2).val = 1 by decide]
      · rw [h1]
        simp [show (1 + 1 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
    have hbij : ∑ b : ι → ZMod 2, toMatrix p (b + Pi.single i 1) (b + Pi.single i 1) =
        ∑ b : ι → ZMod 2, toMatrix p b b :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ (fun _ => rfl)
    simp_rw [hflip, Finset.sum_neg_distrib] at hbij
    rw [Matrix.trace]
    exact CharZero.eq_neg_self_iff.mp hbij.symm
  · exact trace_toMatrix_eq_zero_of_xPart_ne_zero hx

/-- The trace of the matrix of a Pauli operator vanishes unless the operator has no bit flips and
no phase flips. In that case the trace is its overall phase times 2 to the power of the number of
qubits. -/
lemma trace_toMatrix (p : PauliGroup ι) :
    (toMatrix p).trace =
      if p.xPart = 0 ∧ p.zPart = 0 then
        I ^ p.phaseExponent.val * (2 ^ Fintype.card ι : ℂ)
      else 0 := by
  split_ifs with h
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, toMatrix_apply, h.1, h.2, add_zero, ite_true, zero_dotProduct,
      ZMod.val_zero, pow_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  · rw [not_and_or] at h
    rcases h with hx | hz
    · exact trace_toMatrix_eq_zero_of_xPart_ne_zero hx
    · exact trace_toMatrix_eq_zero_of_zPart_ne_zero hz

/-- The matrix of the identity Pauli operator has trace 2 to the power of the number of qubits. -/
lemma trace_toMatrix_one :
    (toMatrix (1 : PauliGroup ι)).trace = (2 ^ Fintype.card ι : ℂ) := by
  simp only [trace_toMatrix, one_xPart, one_zPart, one_phaseExponent, ZMod.val_zero, pow_zero,
    one_mul, and_self, ite_true]

end PauliGroup

end QuantumMechanics
