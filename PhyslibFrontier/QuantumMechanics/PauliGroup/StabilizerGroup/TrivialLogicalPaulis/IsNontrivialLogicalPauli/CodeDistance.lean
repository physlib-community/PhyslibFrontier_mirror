/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import PhyslibFrontier.QuantumMechanics.PauliGroup.RegisterOperatorsOn
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.TrivialLogicalPaulis.IsNontrivialLogicalPauli.Basic
/-!

# Distance and correction of Pauli errors

## i. Overview

The code distance is the least weight of a nontrivial logical Pauli. We use infinity when
there is no such operator. To certify a finite distance, exhibit a nontrivial logical Pauli
of the claimed weight and rule out all lighter nontrivial logical Paulis.

Suppose two Pauli errors have matching syndromes and the sum of their weights is below
the code distance. Undoing either error after the other then recovers every codeword
up to a common global phase.

## ii. Key results

- `codeDistance_eq_iff` : a witness and a lower bound certify a finite distance.
- `inv_mul_mem_trivialLogicalPaulis_iff_of_weight_add_weight_lt_codeDistance` :
  If the sum of two error weights is below the code distance, their syndromes match exactly
  when their relative error is a stabilizer up to phase.
- `exists_registerRepresentation_inv_mul_apply_eq_smul_of_syndrome_eq_of_two_mul_lt_codeDistance` :
  recovery for matching syndromes below half the distance.
- `le_codeDistance_iff_registerOperatorsOn_le_detectableErrors` : the distance bounds the number
  of qubits on which every error, Pauli or not, is detected.
- `star_mul_mem_detectableErrors_of_card_add_card_lt_codeDistance` : the quantum error correction
  condition for arbitrary errors on few qubits.

## iii. Table of contents

- A. Minimum logical weight
- B. Error correction
- C. Arbitrary errors

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B, Eq. (1),
  <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.StabilizerGroup

open scoped CStarAlgebra

variable {ι : Type*} [Fintype ι] (S : StabilizerGroup ι)

/-!

## A. Minimum logical weight

-/

/-- The minimum weight of a nontrivial logical Pauli, or infinity if none exists. -/
noncomputable def codeDistance : ℕ∞ :=
  ⨅ e : PauliGroup ι, ⨅ _ : S.IsNontrivialLogicalPauli e, (e.weight : ℕ∞)

lemma le_codeDistance_iff (d : ℕ∞) :
    d ≤ S.codeDistance ↔ ∀ e, S.IsNontrivialLogicalPauli e → d ≤ e.weight := by
  simp only [codeDistance, le_iInf_iff]

lemma codeDistance_le_weight {e : PauliGroup ι} (h : S.IsNontrivialLogicalPauli e) :
    S.codeDistance ≤ e.weight :=
  (S.le_codeDistance_iff _).mp le_rfl e h

lemma one_le_codeDistance : 1 ≤ S.codeDistance := by
  refine (S.le_codeDistance_iff _).mpr fun e he => ?_
  exact_mod_cast Nat.succ_le_of_lt (S.weight_pos_of_isNontrivialLogicalPauli he)

lemma codeDistance_eq_top_iff :
    S.codeDistance = ⊤ ↔ ¬ ∃ e, S.IsNontrivialLogicalPauli e := by
  rw [← top_le_iff, le_codeDistance_iff]
  simp

/-- If nontrivial logical Paulis exist, some nontrivial logical Pauli has weight equal to
the code distance. -/
lemma exists_weight_eq_codeDistance (h : ∃ e, S.IsNontrivialLogicalPauli e) :
    ∃ e, S.IsNontrivialLogicalPauli e ∧ (e.weight : ℕ∞) = S.codeDistance := by
  classical
  obtain ⟨p, hp⟩ := h
  have hex : ∃ n : ℕ, ∃ e, S.IsNontrivialLogicalPauli e ∧ e.weight = n := ⟨_, p, hp, rfl⟩
  obtain ⟨e, he, hw⟩ := Nat.find_spec hex
  refine ⟨e, he, le_antisymm ((S.le_codeDistance_iff _).mpr ?_) (S.codeDistance_le_weight he)⟩
  intro f hf
  rw [hw]
  exact_mod_cast Nat.find_min' hex (show ∃ q, S.IsNontrivialLogicalPauli q ∧ q.weight =
    f.weight from ⟨f, hf, rfl⟩)

lemma codeDistance_eq_iff (d : ℕ) :
    S.codeDistance = d ↔ (∃ e, S.IsNontrivialLogicalPauli e ∧ e.weight = d) ∧
      ∀ e, S.IsNontrivialLogicalPauli e → d ≤ e.weight := by
  constructor
  · intro hd
    have h : S.codeDistance ≠ ⊤ := by simp [hd]
    rw [Ne, S.codeDistance_eq_top_iff, not_not] at h
    obtain ⟨e, he, hw⟩ := S.exists_weight_eq_codeDistance h
    rw [hd] at hw
    refine ⟨⟨e, he, by exact_mod_cast hw⟩, fun f hf => ?_⟩
    have hle := S.codeDistance_le_weight hf
    rw [hd] at hle
    exact_mod_cast hle
  · rintro ⟨⟨e, he, rfl⟩, hl⟩
    refine le_antisymm (S.codeDistance_le_weight he) ((S.le_codeDistance_iff _).mpr ?_)
    exact fun f hf => by exact_mod_cast hl f hf

/-!

## B. Error correction

-/

variable {e f : PauliGroup ι}

/-- Below distance the only undetected errors are stabilizers up to phase. -/
lemma mem_trivialLogicalPaulis_iff_of_weight_lt_codeDistance
    (hw : (e.weight : ℕ∞) < S.codeDistance) :
    e ∈ S.trivialLogicalPaulis ↔ S.syndrome e = 0 := by
  refine ⟨S.syndrome_eq_zero_of_mem_trivialLogicalPaulis, fun hs => ?_⟩
  by_contra hn
  exact hw.not_ge (S.codeDistance_le_weight
    ((S.isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem e).mpr ⟨hs, hn⟩))

lemma inv_mul_mem_trivialLogicalPaulis_iff_of_weight_add_weight_lt_codeDistance
    (hw : ((e.weight + f.weight : ℕ) : ℕ∞) < S.codeDistance) :
    e⁻¹ * f ∈ S.trivialLogicalPaulis ↔ S.syndrome e = S.syndrome f := by
  have hle := weight_mul_le e⁻¹ f
  rw [weight_inv] at hle
  rw [← syndrome_inv_mul_eq_zero_iff]
  exact S.mem_trivialLogicalPaulis_iff_of_weight_lt_codeDistance
    (lt_of_le_of_lt (by exact_mod_cast hle) hw)

/-- Undoing a candidate with the measured syndrome recovers every codeword up to one
common phase when both errors have weight at most `t` and the distance exceeds `2 * t`. -/
lemma exists_registerRepresentation_inv_mul_apply_eq_smul_of_syndrome_eq_of_two_mul_lt_codeDistance
    [DecidableEq ι] {t : ℕ} (hd : ((2 * t : ℕ) : ℕ∞) < S.codeDistance)
    (he : e.weight ≤ t) (hf : f.weight ≤ t) (hs : S.syndrome e = S.syndrome f) :
    ∃ k : ℕ, ∀ ψ ∈ S.codeSpace,
      (registerRepresentation (e⁻¹ * f) : 𝓑(𝓗[ι → ZMod 2])) ψ = Complex.I ^ k • ψ := by
  have hw : e.weight + f.weight ≤ 2 * t := by omega
  apply S.exists_registerRepresentation_apply_eq_smul_of_mem_trivialLogicalPaulis
  exact (S.inv_mul_mem_trivialLogicalPaulis_iff_of_weight_add_weight_lt_codeDistance
    (e := e) (f := f) (lt_of_le_of_lt (by exact_mod_cast hw) hd)).mpr hs

/-!

## C. Arbitrary errors

-/

variable [DecidableEq ι] {T U : Finset ι} {A B : 𝓑(𝓗[ι → ZMod 2])}

/-- A stabilizer code detects every error on fewer qubits than its distance. -/
lemma registerOperatorsOn_le_detectableErrors_of_card_lt_codeDistance
    (hT : (T.card : ℕ∞) < S.codeDistance) : registerOperatorsOn T ≤ S.detectableErrors := by
  rw [registerOperatorsOn_eq_span, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  refine (S.registerRepresentation_mem_detectableErrors_iff p).mpr fun h => ?_
  have hw : p.weight ≤ T.card := Finset.card_le_card hp
  exact hT.not_ge ((S.codeDistance_le_weight h).trans (by exact_mod_cast hw))

/-- The distance of a stabilizer code is at least `d` exactly when the code detects every error on
fewer than `d` qubits. -/
lemma le_codeDistance_iff_registerOperatorsOn_le_detectableErrors (d : ℕ∞) :
    d ≤ S.codeDistance ↔
      ∀ T : Finset ι, (T.card : ℕ∞) < d → registerOperatorsOn T ≤ S.detectableErrors := by
  refine ⟨fun hd T hT =>
    S.registerOperatorsOn_le_detectableErrors_of_card_lt_codeDistance (hT.trans_le hd),
    fun h => (S.le_codeDistance_iff d).mpr fun e he => not_lt.mp fun hw => ?_⟩
  exact (S.registerRepresentation_mem_detectableErrors_iff e).mp
    (h e.support hw (registerRepresentation_mem_registerOperatorsOn subset_rfl)) he

/-- A stabilizer code satisfies the quantum error correction condition for any two errors whose
numbers of qubits add up to less than its distance. -/
lemma star_mul_mem_detectableErrors_of_card_add_card_lt_codeDistance
    (hd : ((T.card + U.card : ℕ) : ℕ∞) < S.codeDistance) (hA : A ∈ registerOperatorsOn T)
    (hB : B ∈ registerOperatorsOn U) : star A * B ∈ S.detectableErrors := by
  refine S.registerOperatorsOn_le_detectableErrors_of_card_lt_codeDistance
    (lt_of_le_of_lt ?_ hd) (mul_mem_registerOperatorsOn (star_mem_registerOperatorsOn hA) hB)
  exact_mod_cast Finset.card_union_le T U

end QuantumMechanics.PauliGroup.StabilizerGroup
