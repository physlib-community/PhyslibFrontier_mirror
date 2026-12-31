/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.StabilizerGroup
public import Mathlib.LinearAlgebra.Matrix.Dual
/-!

# Logical Pauli bases for CSS codes

## i. Overview

A pair of binary patterns for each encoded qubit specifies its logical X and Z.
The crossing parities give the commutation relations. When the number of pairs
matches the number of encoded qubits, these parities distinguish all logical
Paulis up to stabilizers and phases.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.LogicalBasis` : paired logical X and Z patterns.
- `PauliGroup.CalderbankShorSteaneCode.LogicalBasis.isNontrivialLogicalPauli_iff` :
  a test using logical parities and the syndrome.

## iii. Table of contents

- A. Paired patterns
- B. Completeness
- C. Logical parity tests

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, pp. 25–26,
  <https://arxiv.org/pdf/1302.3428#page=25>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

open Module

/-!

## A. Paired patterns

-/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Representatives of the logical X and Z operators for a CSS code,
with physical qubits indexed by `ι` and encoded qubits by `κ`. -/
structure LogicalBasis (C : CalderbankShorSteaneCode ι) (κ : Type*) [Fintype κ]
    [DecidableEq κ] where
  /-- Bit flips implementing logical X. -/
  xPattern : κ → ι → ZMod 2
  /-- Phase flips implementing logical Z. -/
  zPattern : κ → ι → ZMod 2
  /-- The X patterns have zero syndrome. -/
  xPattern_orthogonal : ∀ i, ∀ w ∈ C.zChecks, w ⬝ᵥ xPattern i = 0
  /-- The Z patterns have zero syndrome. -/
  zPattern_orthogonal : ∀ i, ∀ w ∈ C.xChecks, w ⬝ᵥ zPattern i = 0
  /-- Logical X and Z anticommute precisely on the same encoded qubit. -/
  pairing : ∀ i j, xPattern i ⬝ᵥ zPattern j = if i = j then 1 else 0
  /-- There is one logical X and Z pair per encoded qubit. -/
  card_eq : finrank (ZMod 2) C.xChecks + finrank (ZMod 2) C.zChecks + Fintype.card κ =
    Fintype.card ι

namespace LogicalBasis

variable {C : CalderbankShorSteaneCode ι} (B : C.LogicalBasis κ)

/-- Interchanging bit and phase flips exchanges the logical X and Z bases. -/
def swap : LogicalBasis
    ⟨C.zChecks, C.xChecks, fun x hx z hz => (dotProduct_comm x z).trans (C.orthogonal z hz x hx)⟩
    κ where
  xPattern := B.zPattern
  zPattern := B.xPattern
  xPattern_orthogonal := B.zPattern_orthogonal
  zPattern_orthogonal := B.xPattern_orthogonal
  pairing i j := by
    rw [dotProduct_comm, B.pairing]
    simp [eq_comm]
  card_eq := by simpa only [add_comm (finrank (ZMod 2) C.zChecks)] using B.card_eq

/-!

## B. Completeness

-/

/-- A product of logical X flips anticommutes with a logical Z exactly when it flips
the corresponding encoded qubit. -/
lemma zPattern_dotProduct_sum_smul_xPattern (a : κ → ZMod 2) (j : κ) :
    B.zPattern j ⬝ᵥ (∑ i, a i • B.xPattern i) = a j := by
  rw [dotProduct_comm, sum_dotProduct]
  simp [smul_dotProduct, B.pairing]

/-- A zero-syndrome bit flip is a product of checks exactly when it commutes
with every logical Z in the basis. -/
lemma mem_xChecks_iff {v : ι → ZMod 2} (hv : ∀ w ∈ C.zChecks, w ⬝ᵥ v = 0) :
    v ∈ C.xChecks ↔ ∀ i, B.zPattern i ⬝ᵥ v = 0 := by
  classical
  let e := dotProductEquiv (ZMod 2) ι
  let V := C.zChecks.dualAnnihilator.comap e.toLinearMap
  have mem (u : ι → ZMod 2) : u ∈ V ↔ ∀ w ∈ C.zChecks, w ⬝ᵥ u = 0 := by
    simp only [V, Submodule.mem_comap, Submodule.mem_dualAnnihilator,
      LinearEquiv.coe_toLinearMap, dotProduct_comm _ u]
    rfl
  let f : V →ₗ[ZMod 2] (κ → ZMod 2) :=
    LinearMap.pi fun i => (e (B.zPattern i)).comp V.subtype
  have surj : Function.Surjective f := by
    intro a
    refine ⟨⟨∑ i, a i • B.xPattern i, (mem _).mpr ?_⟩,
      funext (B.zPattern_dotProduct_sum_smul_xPattern a)⟩
    intro w hw
    simp [dotProduct_sum, dotProduct_smul, fun i => B.xPattern_orthogonal i w hw]
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq C.zChecks
  have dimV : finrank (ZMod 2) V = finrank (ZMod 2) C.zChecks.dualAnnihilator := by
    rw [show V = _ from Submodule.comap_equiv_eq_map_symm e C.zChecks.dualAnnihilator]
    exact (Submodule.equivMapOfInjective _ e.symm.injective _).finrank_eq.symm
  have rank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_pi] at rank
  rw [finrank_pi] at dim
  have eq : C.xChecks = (LinearMap.ker f).map V.subtype := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro u hu
      refine ⟨⟨u, (mem _).mpr fun w hw => C.orthogonal w hw u hu⟩,
        LinearMap.mem_ker.mpr (funext fun i => ?_), rfl⟩
      exact (dotProduct_comm (B.zPattern i) u).trans (B.zPattern_orthogonal i u hu)
    · rw [← (Submodule.equivMapOfInjective _ V.subtype_injective (LinearMap.ker f)).finrank_eq]
      have := B.card_eq
      omega
  refine ⟨fun h i => (dotProduct_comm _ _).trans (B.zPattern_orthogonal i v h), fun h => ?_⟩
  rw [eq]
  exact ⟨⟨v, (mem _).mpr hv⟩, LinearMap.mem_ker.mpr (funext h), rfl⟩

/-- A zero-syndrome phase flip is a product of checks exactly when it commutes
with every logical X in the basis. -/
lemma mem_zChecks_iff {v : ι → ZMod 2} (hv : ∀ w ∈ C.xChecks, w ⬝ᵥ v = 0) :
    v ∈ C.zChecks ↔ ∀ i, B.xPattern i ⬝ᵥ v = 0 :=
  B.swap.mem_xChecks_iff hv

/-!

## C. Logical parity tests

-/

/-- A zero-syndrome Pauli acts trivially up to phase exactly when all its logical
X and Z parities vanish. -/
lemma mem_trivialLogicalPaulis_iff {p : PauliGroup ι} (hp : C.stabilizerGroup.syndrome p = 0) :
    p ∈ C.stabilizerGroup.trivialLogicalPaulis ↔
      (∀ i, B.zPattern i ⬝ᵥ p.xPart = 0) ∧ (∀ i, B.xPattern i ⬝ᵥ p.zPart = 0) := by
  obtain ⟨hx, hz⟩ := (C.syndrome_eq_zero_iff p).mp hp
  rw [C.mem_trivialLogicalPaulis_iff, B.mem_xChecks_iff hx, B.mem_zChecks_iff hz]

/-- A Pauli is a nontrivial logical operator exactly when its syndrome vanishes
and it anticommutes with at least one logical basis operator. -/
lemma isNontrivialLogicalPauli_iff (p : PauliGroup ι) :
    C.stabilizerGroup.IsNontrivialLogicalPauli p ↔ C.stabilizerGroup.syndrome p = 0 ∧
      ((∃ i, B.zPattern i ⬝ᵥ p.xPart ≠ 0) ∨ ∃ i, B.xPattern i ⬝ᵥ p.zPart ≠ 0) := by
  rw [StabilizerGroup.isNontrivialLogicalPauli_iff_syndrome_eq_zero_and_notMem]
  refine and_congr_right fun hp => ?_
  rw [B.mem_trivialLogicalPaulis_iff hp, not_and_or, not_forall, not_forall]

end LogicalBasis

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
