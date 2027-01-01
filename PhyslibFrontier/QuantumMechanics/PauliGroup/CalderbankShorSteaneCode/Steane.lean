/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.SteaneChecks
/-!

# The seven-qubit Steane code

## i. Overview

The Steane code encodes one qubit in seven. It uses the same three Hamming checks for
bit and phase flips. When the syndrome vanishes, the parities of the two flip patterns
distinguish a trivial logical operation from a nontrivial one. Nontrivial bit and phase flips
can each act on just the first, second and fourth qubits.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.steane` : the seven-qubit code.
- `PauliGroup.CalderbankShorSteaneCode.finrank_codeSpace_steane` : one logical qubit.
- `PauliGroup.CalderbankShorSteaneCode.isNontrivialLogicalPauli_steane_iff` : parity test.
- `PauliGroup.CalderbankShorSteaneCode.codeDistance_steane` : distance three.
- `PauliGroup.CalderbankShorSteaneCode.star_mul_mem_detectableErrors_steane` : the error
  correction condition for arbitrary single-qubit errors.

## iii. Table of contents

- A. Code and dimension
- B. Syndrome and logical operators
- C. Distance and single-qubit correction

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, p. 18,
  <https://arxiv.org/pdf/1302.3428#page=18>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

open scoped CStarAlgebra

/-!

## A. Code and dimension

-/

/-- The Steane code with X and Z checks from the binary Hamming parity check matrix. -/
def steane : CalderbankShorSteaneCode (Fin 7) :=
  ofChecks steaneChecks steaneChecks steaneChecks_dotProduct_steaneChecks_eq_zero

lemma steane_xChecks : steane.xChecks = Submodule.span (ZMod 2) (Set.range steaneChecks) := rfl

lemma steane_zChecks : steane.zChecks = Submodule.span (ZMod 2) (Set.range steaneChecks) := rfl

/-- The Steane code space has dimension two, encoding one qubit. -/
lemma finrank_codeSpace_steane : Module.finrank ℂ steane.stabilizerGroup.codeSpace = 2 := by
  rw [finrank_codeSpace, steane_xChecks, steane_zChecks, finrank_span_steaneChecks,
    Fintype.card_fin]
  rfl

/-!

## B. Syndrome and logical operators

-/

/-- A Pauli error passes all Steane checks exactly when both flip patterns pass the three
Hamming checks. -/
lemma syndrome_steane_eq_zero_iff (e : PauliGroup (Fin 7)) :
    steane.stabilizerGroup.syndrome e = 0 ↔
      (∀ i, steaneChecks i ⬝ᵥ e.xPart = 0) ∧ (∀ i, steaneChecks i ⬝ᵥ e.zPart = 0) :=
  syndrome_ofChecks_eq_zero_iff steaneChecks steaneChecks
    steaneChecks_dotProduct_steaneChecks_eq_zero e

/-- A Pauli error is a nontrivial Steane logical operator exactly when it passes all checks
and has an odd number of bit flips or an odd number of phase flips. -/
lemma isNontrivialLogicalPauli_steane_iff (e : PauliGroup (Fin 7)) :
    steane.stabilizerGroup.IsNontrivialLogicalPauli e ↔
      steane.stabilizerGroup.syndrome e = 0 ∧
        ((1 : Fin 7 → ZMod 2) ⬝ᵥ e.xPart ≠ 0 ∨ (1 : Fin 7 → ZMod 2) ⬝ᵥ e.zPart ≠ 0) := by
  rw [isNontrivialLogicalPauli_iff, ← and_assoc, ← syndrome_eq_zero_iff, steane_xChecks,
    steane_zChecks]
  apply and_congr_right
  intro h
  obtain ⟨hx, hz⟩ := (syndrome_steane_eq_zero_iff e).mp h
  rw [mem_span_steaneChecks_iff hx, mem_span_steaneChecks_iff hz]

/-- Bit flips on the first, second and fourth qubits form a nontrivial logical operation
in the Steane code. -/
lemma isNontrivialLogicalPauli_steane_pauliX_mul_pauliX_mul_pauliX :
    steane.stabilizerGroup.IsNontrivialLogicalPauli (pauliX 0 * pauliX 1 * pauliX 3) := by
  rw [isNontrivialLogicalPauli_steane_iff, syndrome_steane_eq_zero_iff]
  decide

/-- Phase flips on the first, second and fourth qubits form a nontrivial logical operation
in the Steane code. -/
lemma isNontrivialLogicalPauli_steane_pauliZ_mul_pauliZ_mul_pauliZ :
    steane.stabilizerGroup.IsNontrivialLogicalPauli (pauliZ 0 * pauliZ 1 * pauliZ 3) := by
  rw [isNontrivialLogicalPauli_steane_iff, syndrome_steane_eq_zero_iff]
  decide

/-!

## C. Distance and single-qubit correction

-/

/-- A Pauli error on at most two qubits passes all Steane checks only if it is a global phase. -/
lemma weight_eq_zero_of_syndrome_steane_eq_zero {e : PauliGroup (Fin 7)} (hw : e.weight ≤ 2)
    (hs : steane.stabilizerGroup.syndrome e = 0) : e.weight = 0 := by
  obtain ⟨hx, hz⟩ := (syndrome_steane_eq_zero_iff e).mp hs
  have hzero {v : Fin 7 → ZMod 2} (h : ∀ i, steaneChecks i ⬝ᵥ v = 0)
      (hle : hammingNorm v ≤ e.weight) : v = 0 := by
    by_contra hn
    have := three_le_hammingNorm_of_steaneChecks_dotProduct_eq_zero h hn
    omega
  rw [weight_eq_hammingNorm_xPart_of_zPart_eq_zero (hzero hz e.hammingNorm_zPart_le_weight),
    hzero hx e.hammingNorm_xPart_le_weight]
  decide

/-- The Steane code has distance three. -/
lemma codeDistance_steane : steane.stabilizerGroup.codeDistance = 3 := by
  have h := steane.stabilizerGroup.codeDistance_le_weight
    isNontrivialLogicalPauli_steane_pauliX_mul_pauliX_mul_pauliX
  apply le_antisymm
  · exact h.trans (by decide)
  rw [StabilizerGroup.le_codeDistance_iff]
  intro e he
  have hs := ((isNontrivialLogicalPauli_steane_iff e).mp he).1
  have hn : e.weight ≠ 0 := by
    intro hw
    exact he.2 (steane.stabilizerGroup.mem_trivialLogicalPaulis_of_weight_eq_zero hw)
  have hle : 3 ≤ e.weight := by
    by_contra! hw
    exact hn (weight_eq_zero_of_syndrome_steane_eq_zero (by omega) hs)
  exact_mod_cast hle

variable {e f : PauliGroup (Fin 7)}

/-- The Steane syndrome determines any single-qubit Pauli error up to global phase. -/
lemma exists_inv_mul_eq_imaginaryUnit_pow_of_syndrome_steane_eq
    (he : e.weight ≤ 1) (hf : f.weight ≤ 1)
    (hs : steane.stabilizerGroup.syndrome e = steane.stabilizerGroup.syndrome f) :
    ∃ k : ℕ, e⁻¹ * f = imaginaryUnit ^ k := by
  apply (weight_eq_zero_iff _).mp
  apply weight_eq_zero_of_syndrome_steane_eq_zero _
    ((steane.stabilizerGroup.syndrome_inv_mul_eq_zero_iff e f).mpr hs)
  have h := weight_mul_le e⁻¹ f
  rw [weight_inv] at h
  omega

/-- Undoing a single-qubit Pauli with the measured Steane syndrome corrects any single-qubit
Pauli error up to a common phase on the code space. -/
lemma exists_registerRepresentation_inv_mul_apply_eq_smul_of_syndrome_steane_eq
    (he : e.weight ≤ 1) (hf : f.weight ≤ 1)
    (hs : steane.stabilizerGroup.syndrome e = steane.stabilizerGroup.syndrome f) :
    ∃ k : ℕ, ∀ ψ ∈ steane.stabilizerGroup.codeSpace,
      (registerRepresentation (e⁻¹ * f) : 𝓑(𝓗[Fin 7 → ZMod 2])) ψ = Complex.I ^ k • ψ := by
  apply steane.stabilizerGroup
    |>.exists_registerRepresentation_inv_mul_apply_eq_smul_of_syndrome_eq_of_two_mul_lt_codeDistance
    _ he hf hs
  rw [codeDistance_steane]
  decide

/-- The Steane code satisfies the quantum error correction condition for arbitrary errors on
single qubits. -/
lemma star_mul_mem_detectableErrors_steane {i j : Fin 7} {A B : 𝓑(𝓗[Fin 7 → ZMod 2])}
    (hA : A ∈ registerOperatorsOn {i}) (hB : B ∈ registerOperatorsOn {j}) :
    star A * B ∈ steane.stabilizerGroup.detectableErrors := by
  refine steane.stabilizerGroup.star_mul_mem_detectableErrors_of_card_add_card_lt_codeDistance
    ?_ hA hB
  rw [codeDistance_steane, Finset.card_singleton, Finset.card_singleton]
  decide

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
