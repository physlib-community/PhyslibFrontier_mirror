/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.CodeSpace.DetectableErrors
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.TrivialLogicalPaulis.Basic
/-!

# Nontrivial logical Pauli operators

## i. Overview

A zero syndrome tells us that the state remains in the code space, not that the encoded
information is intact. A stabilizer up to phase leaves the encoded information unchanged.
A nontrivial logical Pauli can change it without triggering any check. Multiplying such an
error by a stabilizer can change its weight but not its action on codewords.

## ii. Key results

- `isNontrivialLogicalPauli_iff` : the centralizer criterion.
- `isNontrivialLogicalPauli_mul_iff_of_right_mem_trivialLogicalPaulis` : invariance under
  right multiplication by a trivial logical Pauli.
- `isNontrivialLogicalPauli_inv_mul_iff` : logical errors after correction.
- `registerRepresentation_mem_detectableErrors_iff` : the code detects every Pauli error except
  the nontrivial logical Paulis.

## iii. Table of contents

- A. Nontrivial logical operators
- B. Representatives and relative errors
- C. Detectable Pauli errors

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B,
  <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.StabilizerGroup

open scoped CStarAlgebra InnerProductSpace

variable {ι : Type*} [Fintype ι] (S : StabilizerGroup ι)

/-!

## A. Nontrivial logical operators

-/

/-- A Pauli with zero syndrome that is not a stabilizer up to phase. -/
def IsNontrivialLogicalPauli (e : PauliGroup ι) : Prop :=
  S.syndrome e = 0 ∧ e ∉ S.trivialLogicalPaulis

lemma isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem (e : PauliGroup ι) :
    S.IsNontrivialLogicalPauli e ↔ S.syndrome e = 0 ∧ e ∉ S.trivialLogicalPaulis := Iff.rfl

lemma isNontrivialLogicalPauli_iff (e : PauliGroup ι) :
    S.IsNontrivialLogicalPauli e ↔
      e ∈ Subgroup.centralizer (S : Set (PauliGroup ι)) ∧ e ∉ S.trivialLogicalPaulis := by
  rw [isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem, syndrome_eq_zero_iff]

lemma weight_pos_of_isNontrivialLogicalPauli {e : PauliGroup ι}
    (h : S.IsNontrivialLogicalPauli e) : 0 < e.weight :=
  Nat.pos_of_ne_zero fun he =>
    ((S.isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem e).mp h).2
      (S.mem_trivialLogicalPaulis_of_weight_eq_zero he)

/-!

## B. Representatives and relative errors

-/

lemma isNontrivialLogicalPauli_mul_iff_of_right_mem_trivialLogicalPaulis
    (e : PauliGroup ι) {p : PauliGroup ι}
    (hp : p ∈ S.trivialLogicalPaulis) :
    S.IsNontrivialLogicalPauli (e * p) ↔ S.IsNontrivialLogicalPauli e := by
  rw [isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem,
    isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem, syndrome_mul,
    S.syndrome_eq_zero_of_mem_trivialLogicalPaulis hp, add_zero,
    S.trivialLogicalPaulis.mul_mem_cancel_right hp]

lemma isNontrivialLogicalPauli_mul_iff_of_left_mem_trivialLogicalPaulis
    {p : PauliGroup ι} (hp : p ∈ S.trivialLogicalPaulis) (e : PauliGroup ι) :
    S.IsNontrivialLogicalPauli (p * e) ↔ S.IsNontrivialLogicalPauli e := by
  rw [isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem,
    isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem, syndrome_mul,
    S.syndrome_eq_zero_of_mem_trivialLogicalPaulis hp, zero_add,
    S.trivialLogicalPaulis.mul_mem_cancel_left hp]

lemma isNontrivialLogicalPauli_inv_iff (e : PauliGroup ι) :
    S.IsNontrivialLogicalPauli e⁻¹ ↔ S.IsNontrivialLogicalPauli e := by
  rw [isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem,
    isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem, syndrome_inv,
    S.trivialLogicalPaulis.inv_mem_iff]

/-- Undoing a candidate error after the actual error leaves a nontrivial logical error
exactly when their syndromes match and the resulting Pauli is not a stabilizer up to phase. -/
lemma isNontrivialLogicalPauli_inv_mul_iff (e f : PauliGroup ι) :
    S.IsNontrivialLogicalPauli (e⁻¹ * f) ↔
      S.syndrome e = S.syndrome f ∧ e⁻¹ * f ∉ S.trivialLogicalPaulis := by
  rw [isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem,
    syndrome_inv_mul_eq_zero_iff]

/-!

## C. Detectable Pauli errors

-/

/-- A stabilizer code detects a Pauli error exactly when it is not a nontrivial logical Pauli. -/
lemma registerRepresentation_mem_detectableErrors_iff [DecidableEq ι] (e : PauliGroup ι) :
    (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ∈ S.detectableErrors ↔
      ¬ S.IsNontrivialLogicalPauli e := by
  rw [mem_detectableErrors_iff_exists_forall_inner_eq]
  refine ⟨fun ⟨c, hc⟩ h => h.2 ?_, fun h => ?_⟩
  · refine (S.mem_trivialLogicalPaulis_iff_exists_registerRepresentation_apply_eq_smul e).mpr
      ⟨c, fun ψ hψ => ?_⟩
    exact S.eq_smul_of_forall_inner_eq
      (S.registerRepresentation_apply_mem_codeSpace_of_syndrome_eq_zero h.1 hψ) hψ
      fun φ hφ => hc φ hφ ψ hψ
  · by_cases hs : S.syndrome e = 0
    · have ht : e ∈ S.trivialLogicalPaulis := by
        by_contra ht
        exact h ⟨hs, ht⟩
      obtain ⟨c, hc⟩ :=
        (S.mem_trivialLogicalPaulis_iff_exists_registerRepresentation_apply_eq_smul e).mp ht
      exact ⟨c, fun φ _ ψ hψ => by rw [hc ψ hψ, inner_smul_right]⟩
    · exact ⟨0, fun φ hφ ψ hψ => by
        rw [zero_mul, S.inner_registerRepresentation_eq_zero_of_syndrome_ne_zero hs hφ hψ]⟩

end QuantumMechanics.PauliGroup.StabilizerGroup
