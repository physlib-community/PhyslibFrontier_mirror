/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.Basic
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.CodeSpace.Finrank
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.TrivialLogicalPaulis.IsNontrivialLogicalPauli.Basic
/-!

# The stabilizer group of a CSS code

## i. Overview

A CSS stabilizer is a product of an X check followed in the written product by a Z check.
In this order the Pauli phase exponent is zero. Orthogonality ensures that reversing the
order introduces no sign. Each independent binary check halves the code space dimension.
The X checks measure phase errors and the Z checks measure bit errors.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.stabilizerGroup` : the stabilizer group of a CSS code.
- `PauliGroup.CalderbankShorSteaneCode.finrank_codeSpace` :
  code space dimension from the two check ranks.
- `PauliGroup.CalderbankShorSteaneCode.isNontrivialLogicalPauli_iff` :
  binary tests for a logical error.

## iii. Table of contents

- A. Stabilizers and generators
- B. Code space and dimension
- C. Syndrome and logical errors

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B,
  <https://arxiv.org/pdf/1302.3428#page=11>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

open scoped CStarAlgebra

variable {ι : Type*} [Fintype ι] (C : CalderbankShorSteaneCode ι)

/-!

## A. Stabilizers and generators

-/

/-- The stabilizer group of a CSS code, with one element for each pair of binary checks. -/
def stabilizerGroup : StabilizerGroup ι where
  carrier := {p | p.phaseExponent = 0 ∧ p.xPart ∈ C.xChecks ∧ p.zPart ∈ C.zChecks}
  one_mem' := ⟨rfl, C.xChecks.zero_mem, C.zChecks.zero_mem⟩
  mul_mem' := by
    rintro p q ⟨hp, hx, hz⟩ ⟨hq, hx', hz'⟩
    refine ⟨?_, C.xChecks.add_mem hx hx', C.zChecks.add_mem hz hz'⟩
    simp [mul_phaseExponent, hp, hq, C.orthogonal _ hz _ hx']
  inv_mem' := by
    rintro p ⟨hp, hx, hz⟩
    refine ⟨?_, hx, hz⟩
    simp [inv_phaseExponent, hp, C.orthogonal _ hz _ hx]
  commute' := by
    rintro p ⟨_, hx, hz⟩ q ⟨_, hx', hz'⟩
    rw [commute_iff, C.orthogonal _ hz _ hx', dotProduct_comm, C.orthogonal _ hz' _ hx,
      zero_add]
  neg_one_notMem' := fun h => (by decide : (2 : ZMod 4) ≠ 0) h.1

lemma mem_stabilizerGroup_iff (p : PauliGroup ι) :
    p ∈ C.stabilizerGroup ↔ p.phaseExponent = 0 ∧ p.xPart ∈ C.xChecks ∧ p.zPart ∈ C.zChecks :=
  Iff.rfl

lemma mem_stabilizerGroup_of_mem_xChecks {x : ι → ZMod 2} (hx : x ∈ C.xChecks) :
    (⟨0, x, 0⟩ : PauliGroup ι) ∈ C.stabilizerGroup :=
  ⟨rfl, hx, C.zChecks.zero_mem⟩

lemma mem_stabilizerGroup_of_mem_zChecks {z : ι → ZMod 2} (hz : z ∈ C.zChecks) :
    (⟨0, 0, z⟩ : PauliGroup ι) ∈ C.stabilizerGroup :=
  ⟨rfl, C.xChecks.zero_mem, hz⟩

/-- Each CSS stabilizer factors into its pure X and pure Z checks. -/
lemma eq_mul_of_mem_stabilizerGroup {p : PauliGroup ι} (hp : p ∈ C.stabilizerGroup) :
    p = ⟨0, p.xPart, 0⟩ * ⟨0, 0, p.zPart⟩ := by
  have h := ((C.mem_stabilizerGroup_iff p).mp hp).1
  apply PauliGroup.ext <;> simp [mul_phaseExponent, h]

/-- The pure X and pure Z checks generate the entire CSS stabilizer group. -/
lemma closure_eq_stabilizerGroup :
    Subgroup.closure ((fun x => (⟨0, x, 0⟩ : PauliGroup ι)) '' (C.xChecks : Set _) ∪
      (fun z => (⟨0, 0, z⟩ : PauliGroup ι)) '' (C.zChecks : Set _)) =
      C.stabilizerGroup.toSubgroup := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact C.mem_stabilizerGroup_of_mem_xChecks hx
    · exact C.mem_stabilizerGroup_of_mem_zChecks hz
  · intro p hp
    obtain ⟨_, hx, hz⟩ := (C.mem_stabilizerGroup_iff p).mp hp
    rw [C.eq_mul_of_mem_stabilizerGroup hp]
    exact mul_mem (Subgroup.subset_closure (.inl ⟨_, hx, rfl⟩))
      (Subgroup.subset_closure (.inr ⟨_, hz, rfl⟩))

/-!

## B. Code space and dimension

-/

/-- A CSS codeword is precisely a state fixed by each pure X and pure Z check. -/
lemma mem_codeSpace_iff [DecidableEq ι] (ψ : 𝓗[ι → ZMod 2]) :
    ψ ∈ C.stabilizerGroup.codeSpace ↔
      (∀ x ∈ C.xChecks, (registerRepresentation ⟨0, x, 0⟩ : 𝓑(𝓗[ι → ZMod 2])) ψ = ψ) ∧
      (∀ z ∈ C.zChecks, (registerRepresentation ⟨0, 0, z⟩ : 𝓑(𝓗[ι → ZMod 2])) ψ = ψ) := by
  rw [StabilizerGroup.mem_codeSpace_iff]
  refine ⟨fun h => ⟨fun _ hx => h _ (C.mem_stabilizerGroup_of_mem_xChecks hx),
    fun _ hz => h _ (C.mem_stabilizerGroup_of_mem_zChecks hz)⟩, ?_⟩
  rintro ⟨hX, hZ⟩ p hp
  obtain ⟨_, hx, hz⟩ := (C.mem_stabilizerGroup_iff p).mp hp
  rw [C.eq_mul_of_mem_stabilizerGroup hp, registerRepresentation_mul_apply, hZ _ hz, hX _ hx]

/-- The number of CSS stabilizers is the product of the sizes of the two check spaces. -/
lemma natCard_stabilizerGroup :
    Nat.card C.stabilizerGroup = Nat.card C.xChecks * Nat.card C.zChecks := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun p => (⟨p.val.xPart, p.property.2.1⟩, ⟨p.val.zPart, p.property.2.2⟩)
    invFun := fun a => ⟨⟨0, a.1, a.2⟩, rfl, a.1.property, a.2.property⟩
    left_inv := fun p => Subtype.ext (PauliGroup.ext p.property.1.symm rfl rfl)
    right_inv := fun _ => rfl }

/-- Each independent X or Z check halves the dimension of the CSS code space. -/
lemma finrank_codeSpace [DecidableEq ι] :
    Module.finrank ℂ C.stabilizerGroup.codeSpace = 2 ^ (Fintype.card ι -
      (Module.finrank (ZMod 2) C.xChecks + Module.finrank (ZMod 2) C.zChecks)) := by
  apply C.stabilizerGroup.finrank_codeSpace_eq_pow_sub_of_natCard_eq_pow
  rw [natCard_stabilizerGroup, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C.zChecks), Nat.card_zmod, pow_add]

/-!

## C. Syndrome and logical errors

-/

/-- An X check measures the parity of the phase flips on its qubits. -/
lemma syndrome_apply_of_mem_xChecks (e : PauliGroup ι) {x : ι → ZMod 2} (hx : x ∈ C.xChecks) :
    C.stabilizerGroup.syndrome e ⟨_, C.mem_stabilizerGroup_of_mem_xChecks hx⟩ =
      x ⬝ᵥ e.zPart := by
  simp [StabilizerGroup.syndrome_apply]

/-- A Z check measures the parity of the bit flips on its qubits. -/
lemma syndrome_apply_of_mem_zChecks (e : PauliGroup ι) {z : ι → ZMod 2} (hz : z ∈ C.zChecks) :
    C.stabilizerGroup.syndrome e ⟨_, C.mem_stabilizerGroup_of_mem_zChecks hz⟩ =
      z ⬝ᵥ e.xPart := by
  simp [StabilizerGroup.syndrome_apply]

/-- A CSS error goes undetected exactly when its bit flips pass every Z check and its
phase flips pass every X check. -/
lemma syndrome_eq_zero_iff (e : PauliGroup ι) :
    C.stabilizerGroup.syndrome e = 0 ↔
      (∀ z ∈ C.zChecks, z ⬝ᵥ e.xPart = 0) ∧ (∀ x ∈ C.xChecks, x ⬝ᵥ e.zPart = 0) := by
  constructor
  · intro h
    constructor
    · intro z hz
      rw [← C.syndrome_apply_of_mem_zChecks e hz, h, Pi.zero_apply]
    · intro x hx
      rw [← C.syndrome_apply_of_mem_xChecks e hx, h, Pi.zero_apply]
  · rintro ⟨hZ, hX⟩
    funext p
    obtain ⟨_, hx, hz⟩ := (C.mem_stabilizerGroup_iff p.val).mp p.property
    rw [StabilizerGroup.syndrome_apply, hZ _ hz, hX _ hx, zero_add, Pi.zero_apply]

/-- An error is a CSS stabilizer up to phase exactly when its bit-flip pattern is an X check
and its phase-flip pattern is a Z check. -/
lemma mem_trivialLogicalPaulis_iff (e : PauliGroup ι) :
    e ∈ C.stabilizerGroup.trivialLogicalPaulis ↔ e.xPart ∈ C.xChecks ∧ e.zPart ∈ C.zChecks := by
  rw [StabilizerGroup.mem_trivialLogicalPaulis_iff_exists_mem_and_xPart_eq_and_zPart_eq]
  constructor
  · rintro ⟨p, hp, hx, hz⟩
    rw [hx, hz]
    exact ((C.mem_stabilizerGroup_iff p).mp hp).2
  · exact fun h => ⟨⟨0, e.xPart, e.zPart⟩, ⟨rfl, h⟩, rfl, rfl⟩

/-- An undetected CSS error is a nontrivial logical Pauli exactly when at least one flip
pattern lies outside its check space. -/
lemma isNontrivialLogicalPauli_iff (e : PauliGroup ι) :
    C.stabilizerGroup.IsNontrivialLogicalPauli e ↔
      (∀ z ∈ C.zChecks, z ⬝ᵥ e.xPart = 0) ∧ (∀ x ∈ C.xChecks, x ⬝ᵥ e.zPart = 0) ∧
      (e.xPart ∉ C.xChecks ∨ e.zPart ∉ C.zChecks) := by
  rw [StabilizerGroup.isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem,
    syndrome_eq_zero_iff, mem_trivialLogicalPaulis_iff, and_assoc, not_and_or]

/-- A pure bit flip is a nontrivial CSS logical operator exactly when it passes all Z checks
but is not an X check. -/
lemma isNontrivialLogicalPauli_iff_of_zPart_eq_zero {e : PauliGroup ι} (h : e.zPart = 0) :
    C.stabilizerGroup.IsNontrivialLogicalPauli e ↔
      (∀ z ∈ C.zChecks, z ⬝ᵥ e.xPart = 0) ∧ e.xPart ∉ C.xChecks := by
  simp [C.isNontrivialLogicalPauli_iff, h]

/-- A pure phase flip is a nontrivial CSS logical operator exactly when it passes all X checks
but is not a Z check. -/
lemma isNontrivialLogicalPauli_iff_of_xPart_eq_zero {e : PauliGroup ι} (h : e.xPart = 0) :
    C.stabilizerGroup.IsNontrivialLogicalPauli e ↔
      (∀ x ∈ C.xChecks, x ⬝ᵥ e.zPart = 0) ∧ e.zPart ∉ C.zChecks := by
  simp [C.isNontrivialLogicalPauli_iff, h]

/-- At least one pure component of a nontrivial CSS logical Pauli is itself nontrivial. -/
lemma isNontrivialLogicalPauli_xPart_or_zPart {e : PauliGroup ι}
    (he : C.stabilizerGroup.IsNontrivialLogicalPauli e) :
    C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, e.xPart, 0⟩ ∨
      C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, 0, e.zPart⟩ := by
  rw [C.isNontrivialLogicalPauli_iff_of_zPart_eq_zero rfl,
    C.isNontrivialLogicalPauli_iff_of_xPart_eq_zero rfl]
  obtain ⟨hz, hx, h | h⟩ := (C.isNontrivialLogicalPauli_iff e).mp he
  · exact .inl ⟨hz, h⟩
  · exact .inr ⟨hx, h⟩

variable {κ ν : Type*} (X : κ → ι → ZMod 2) (Z : ν → ι → ZMod 2)
  (h : ∀ j k, Z j ⬝ᵥ X k = 0)

/-- A CSS error has zero syndrome exactly when both flip patterns pass every supplied
row of the opposite type. -/
lemma syndrome_ofChecks_eq_zero_iff (e : PauliGroup ι) :
    (ofChecks X Z h).stabilizerGroup.syndrome e = 0 ↔
      (∀ j, Z j ⬝ᵥ e.xPart = 0) ∧ (∀ k, X k ⬝ᵥ e.zPart = 0) := by
  rw [syndrome_eq_zero_iff]
  constructor
  · rintro ⟨hz, hx⟩
    exact ⟨fun j => hz _ (mem_ofChecks_zChecks X Z h j),
      fun k => hx _ (mem_ofChecks_xChecks X Z h k)⟩
  · rintro ⟨hz, hx⟩
    constructor
    all_goals
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        first | exact hz i | exact hx i
      | zero => simp
      | add _ _ _ _ ha hb => rw [add_dotProduct, ha, hb, zero_add]
      | smul _ _ _ ha => rw [smul_dotProduct, ha, smul_zero]

/-- A nontrivial CSS logical Pauli passes every supplied check but has a flip pattern
outside its corresponding row span. -/
lemma isNontrivialLogicalPauli_ofChecks_iff (e : PauliGroup ι) :
    (ofChecks X Z h).stabilizerGroup.IsNontrivialLogicalPauli e ↔
      (∀ j, Z j ⬝ᵥ e.xPart = 0) ∧ (∀ k, X k ⬝ᵥ e.zPart = 0) ∧
      (e.xPart ∉ Submodule.span (ZMod 2) (Set.range X) ∨
        e.zPart ∉ Submodule.span (ZMod 2) (Set.range Z)) := by
  rw [StabilizerGroup.isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem,
    syndrome_ofChecks_eq_zero_iff, mem_trivialLogicalPaulis_iff, ofChecks_xChecks,
    ofChecks_zChecks, and_assoc, not_and_or]

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
