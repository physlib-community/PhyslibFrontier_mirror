/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli
public import PhyslibFrontier.QuantumMechanics.HilbertSpaces.FiniteTarget.Operators
public import PhyslibFrontier.QuantumMechanics.PauliGroup.Support
public import PhyslibFrontier.QuantumMechanics.PauliGroup.ToMatrix
/-!

# The Pauli group as unitary operators on the register

## i. Overview

The states of a register of qubits labelled by `ι` form the Hilbert space `𝓗[ι → ZMod 2]`, with one
basis state for every bit string. An error in the Pauli group changes the state of the register.
This file gives the corresponding unitary operator, and shows that a product of errors acts as the
product of the operators.

The operator of `pauliX i` flips the bit of the qubit `i`, and the operator of `pauliZ i` changes
the sign of the basis states in which this bit is `1`. On the qubit `i` they act as the Pauli gates
`Qubit.pauli` of a single qubit, and they leave the other qubits alone.

Different elements of the Pauli group act as different operators. So relations between Pauli
operators can be checked in the Pauli group, by computing with bit strings. The element `-1` acts
as minus the identity, which leaves no nonzero state fixed. This is why the stabilizer group of a
code may not contain `-1`.

## ii. Key results

- `PauliGroup.registerRepresentation` : the unitary operators of the Pauli group on the register.
- `PauliGroup.registerRepresentation_apply_basisFun` : the action on the basis states.
- `PauliGroup.registerRepresentation_injective` : different elements act as different operators.
- `PauliGroup.isSelfAdjoint_registerRepresentation_iff` : the elements that act as observables are
  those that square to the identity.
- `PauliGroup.toOperator_symm_registerRepresentation_pauliX_apply` and the same for `pauliY` and
  `pauliZ` : on their qubit, the Pauli operators act as the Pauli gates of a single qubit.

## iii. Table of contents

- A. The representation
- B. The action on states
- C. Signs, phases and faithfulness
- D. Observables
- E. The Pauli operators on a single qubit
  - E.1. The action on the basis states
  - E.2. Agreement with the Pauli gates of a qubit

## iv. References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, Quantum error correction via codes
  over GF(4), IEEE Trans. Inf. Theory 44 (1998), 1369–1387, Section 2, equation (2) (the action of
  the bit flips and the phase flips on the basis states),
  <https://ar5iv.labs.arxiv.org/html/quant-ph/9608006#S2.E2>.
  [ref: calderbank_rains_shor_sloane_1998]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the Pauli group and
  stabilizer codes), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.5.1
  (the stabilizer formalism). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics

namespace PauliGroup

open Matrix Complex FiniteHilbertSpace
open scoped CStarAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!

## A. The representation

-/

/-- The representation of the Pauli group on the Hilbert space of the register, by unitary
operators. -/
noncomputable def registerRepresentation : PauliGroup ι →* unitary 𝓑(𝓗[ι → ZMod 2]) :=
  ((toOperator : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ ≃⋆ₐ[ℂ] 𝓑(𝓗[ι → ZMod 2])) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →* 𝓑(𝓗[ι → ZMod 2])).comp toMatrix |>.codRestrict _
    fun p => by
      have hstar : star (toMatrix p) = toMatrix p⁻¹ := conjTranspose_toMatrix p
      refine Unitary.map_mem toOperator ?_
      rw [Unitary.mem_iff, hstar, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one]
      exact ⟨rfl, rfl⟩

/-- The operator of an element of the Pauli group on the register is the one given by its
matrix. -/
lemma coe_registerRepresentation (p : PauliGroup ι) :
    (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) = toOperator (toMatrix p) := rfl

/-- The trace of the operator of an element of the Pauli group is the trace of its matrix. -/
lemma trace_registerRepresentation (p : PauliGroup ι) :
    LinearMap.trace ℂ 𝓗[ι → ZMod 2]
        (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])).toLinearMap = (toMatrix p).trace := by
  rw [coe_registerRepresentation, trace_toOperator]

/-!

## B. The action on states

-/

/-- The amplitudes of a state of the register transform by the matrix of the element of the Pauli
group that acts on it. -/
lemma registerRepresentation_apply_val_eq_mulVec (p : PauliGroup ι) (ψ : 𝓗[ι → ZMod 2]) :
    ((registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) ψ).val.ofLp = toMatrix p *ᵥ ψ.val.ofLp := by
  rw [coe_registerRepresentation, toOperator_apply_val_eq_mulVec]

/-- A product of errors acts on a state of the register as the second error followed by the
first. -/
lemma registerRepresentation_mul_apply (p q : PauliGroup ι) (ψ : 𝓗[ι → ZMod 2]) :
    (registerRepresentation (p * q) : 𝓑(𝓗[ι → ZMod 2])) ψ =
      (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2]))
        ((registerRepresentation q : 𝓑(𝓗[ι → ZMod 2])) ψ) := by
  rw [map_mul]
  rfl

/-- The identity element of the Pauli group leaves every state of the register unchanged. -/
lemma registerRepresentation_one_apply (ψ : 𝓗[ι → ZMod 2]) :
    (registerRepresentation (1 : PauliGroup ι) : 𝓑(𝓗[ι → ZMod 2])) ψ = ψ := by
  rw [map_one]
  rfl

/-- An element `p` of the Pauli group moves the amplitude of the bit string `a + p.xPart` to `a`,
times its overall phase and the signs of its phase flips. -/
lemma registerRepresentation_apply_val (p : PauliGroup ι) (ψ : 𝓗[ι → ZMod 2]) (a : ι → ZMod 2) :
    ((registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) ψ).val a =
      I ^ p.phaseExponent.val * (-1) ^ (p.zPart ⬝ᵥ (a + p.xPart)).val * ψ.val (a + p.xPart) := by
  simp [registerRepresentation_apply_val_eq_mulVec, mulVec, dotProduct, toMatrix_apply,
    eq_add_xPart_iff p a]

/-- An element `p` of the Pauli group sends the basis state of the bit string `b` to the basis state
of `b + p.xPart`, times its overall phase and a sign `-1` for every phase flip on a qubit whose bit
in `b` is `1`. -/
lemma registerRepresentation_apply_basisFun (p : PauliGroup ι) (b : ι → ZMod 2) :
    (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) (basisFun _ b) =
      (I ^ p.phaseExponent.val * (-1) ^ (p.zPart ⬝ᵥ b).val) • basisFun _ (b + p.xPart) := by
  ext a
  rw [registerRepresentation_apply_val]
  by_cases h : b = a + p.xPart
  · rw [← h, (eq_add_xPart_iff p a b).mpr h]
    simp [basisFun_apply]
  · simp [basisFun_apply, Ne.symm h, mt (eq_add_xPart_iff p a b).mp h]

/-!

## C. Signs, phases and faithfulness

-/

/-- Changing the sign of an element of the Pauli group changes the sign of its operator on the
register. -/
@[simp]
lemma registerRepresentation_neg (p : PauliGroup ι) :
    registerRepresentation (-p) = -registerRepresentation p := by
  ext1
  simp [coe_registerRepresentation, Unitary.coe_neg]

/-- The phase `imaginaryUnit` acts on the register as multiplication by the imaginary unit. -/
@[simp]
lemma registerRepresentation_imaginaryUnit :
    (registerRepresentation (imaginaryUnit : PauliGroup ι) : 𝓑(𝓗[ι → ZMod 2])) = I • 1 := by
  simp [coe_registerRepresentation]

/-- Elements of the Pauli group that act on the register in the same way are equal. -/
lemma registerRepresentation_injective :
    Function.Injective (registerRepresentation : PauliGroup ι →* unitary 𝓑(𝓗[ι → ZMod 2])) :=
  fun _ _ h => toMatrix_injective (toOperator.injective (congrArg Subtype.val h))

/-!

## D. Observables

-/

/-- An element of the Pauli group acts on the register as an observable exactly when it squares to
the identity. -/
lemma isSelfAdjoint_registerRepresentation_iff (p : PauliGroup ι) :
    IsSelfAdjoint (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) ↔ p * p = 1 := by
  rw [isSelfAdjoint_iff, ← Unitary.coe_star, Subtype.coe_inj, Unitary.star_eq_inv, ← map_inv,
    registerRepresentation_injective.eq_iff, inv_eq_iff_mul_eq_one]

/-!

## E. The Pauli operators on a single qubit

### E.1. The action on the basis states

-/

/-- The operator of `pauliX i` flips the bit of the qubit `i`. -/
lemma registerRepresentation_pauliX_apply_basisFun (i : ι) (b : ι → ZMod 2) :
    (registerRepresentation (pauliX i) : 𝓑(𝓗[ι → ZMod 2])) (basisFun _ b) =
      basisFun _ (b + Pi.single i 1) := by
  simp [registerRepresentation_apply_basisFun]

/-- The operator of `pauliY i` flips the bit `b i` of the qubit `i`. The state is multiplied by the
imaginary unit, and by a sign `-1` if `b i` is `1`. -/
lemma registerRepresentation_pauliY_apply_basisFun (i : ι) (b : ι → ZMod 2) :
    (registerRepresentation (pauliY i) : 𝓑(𝓗[ι → ZMod 2])) (basisFun _ b) =
      (I * (-1) ^ (b i).val) • basisFun _ (b + Pi.single i 1) := by
  simp [registerRepresentation_apply_basisFun, ZMod.val_one'']

/-- The operator of `pauliZ i` changes the sign of the basis states in which the qubit `i` has the
bit `1`. -/
lemma registerRepresentation_pauliZ_apply_basisFun (i : ι) (b : ι → ZMod 2) :
    (registerRepresentation (pauliZ i) : 𝓑(𝓗[ι → ZMod 2])) (basisFun _ b) =
      (-1 : ℂ) ^ (b i).val • basisFun _ b := by
  simp [registerRepresentation_apply_basisFun]

/-!

### E.2. Agreement with the Pauli gates of a qubit

-/

/-- An element of the Pauli group whose support is at most the qubit `i` acts as a single-qubit gate
`A` on this qubit and leaves the other qubits alone. The matrix of `A` is the one given by the
phase, bit flip and phase flip of the element. -/
lemma toOperator_symm_registerRepresentation_apply_of_support_subset_singleton
    {p : PauliGroup ι} {i : ι} (hp : p.support ⊆ {i}) (A : 𝓑(Qubit))
    (hA : ∀ s t : Fin 2, toOperator.symm A s t =
      if ZMod.finEquiv 2 s = ZMod.finEquiv 2 t + p.xPart i then
        I ^ p.phaseExponent.val * (-1) ^ (p.zPart i * ZMod.finEquiv 2 t).val
      else 0) (a b : ι → ZMod 2) :
    toOperator.symm (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) a b =
      if ∀ j, j ≠ i → a j = b j then
        toOperator.symm A ((ZMod.finEquiv 2).symm (a i)) ((ZMod.finEquiv 2).symm (b i))
      else 0 := by
  simp only [coe_registerRepresentation, StarAlgEquiv.symm_apply_apply, toMatrix_apply, hA,
    eq_add_xPart_iff_of_support_subset_singleton hp,
    zPart_dotProduct_of_support_subset_singleton hp, ite_and, RingEquiv.apply_symm_apply]

/-- The operator of `pauliX i` acts as the gate `Qubit.pauli 1` on the qubit `i` and leaves the
other qubits alone. -/
lemma toOperator_symm_registerRepresentation_pauliX_apply (i : ι) (a b : ι → ZMod 2) :
    toOperator.symm (registerRepresentation (pauliX i) : 𝓑(𝓗[ι → ZMod 2])) a b =
      if ∀ j, j ≠ i → a j = b j then
        toOperator.symm (Qubit.pauli 1) ((ZMod.finEquiv 2).symm (a i))
          ((ZMod.finEquiv 2).symm (b i))
      else 0 := by
  refine toOperator_symm_registerRepresentation_apply_of_support_subset_singleton
    (support_pauliX i).subset _ (fun s t => ?_) a b
  fin_cases s <;> fin_cases t <;>
    simp [Qubit.pauli_one, CharTwo.add_self_eq_zero]

/-- The operator of `pauliY i` acts as the gate `Qubit.pauli 2` on the qubit `i` and leaves the
other qubits alone. -/
lemma toOperator_symm_registerRepresentation_pauliY_apply (i : ι) (a b : ι → ZMod 2) :
    toOperator.symm (registerRepresentation (pauliY i) : 𝓑(𝓗[ι → ZMod 2])) a b =
      if ∀ j, j ≠ i → a j = b j then
        toOperator.symm (Qubit.pauli 2) ((ZMod.finEquiv 2).symm (a i))
          ((ZMod.finEquiv 2).symm (b i))
      else 0 := by
  refine toOperator_symm_registerRepresentation_apply_of_support_subset_singleton
    (support_pauliY i).subset _ (fun s t => ?_) a b
  fin_cases s <;> fin_cases t <;>
    simp [Qubit.pauli_two, ZMod.val_one'', CharTwo.add_self_eq_zero]

/-- The operator of `pauliZ i` acts as the gate `Qubit.pauli 3` on the qubit `i` and leaves the
other qubits alone. -/
lemma toOperator_symm_registerRepresentation_pauliZ_apply (i : ι) (a b : ι → ZMod 2) :
    toOperator.symm (registerRepresentation (pauliZ i) : 𝓑(𝓗[ι → ZMod 2])) a b =
      if ∀ j, j ≠ i → a j = b j then
        toOperator.symm (Qubit.pauli 3) ((ZMod.finEquiv 2).symm (a i))
          ((ZMod.finEquiv 2).symm (b i))
      else 0 := by
  refine toOperator_symm_registerRepresentation_apply_of_support_subset_singleton
    (support_pauliZ i).subset _ (fun s t => ?_) a b
  fin_cases s <;> fin_cases t <;>
    simp [Qubit.pauli_three, ZMod.val_one'', CharTwo.add_self_eq_zero]

end PauliGroup

end QuantumMechanics
