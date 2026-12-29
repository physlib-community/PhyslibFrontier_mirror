/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.CodeSpace.Basic
/-!

# Error syndromes of a stabilizer code

## i. Overview

A Pauli error can reverse the sign of a stabilizer measurement on a codeword.
The syndrome records each reversal as a bit. We index the bits by all stabilizers so that
comparing syndromes does not depend on a choice of generators. In practice one only needs
to measure the generators, since multiplying checks adds their bits modulo two.

Two errors have the same syndrome precisely when undoing the first after the second leaves
an operator commuting with every stabilizer. This residual operator preserves the code space
but may still act on the encoded information.

## ii. Key results

- `PauliGroup.StabilizerGroup.syndrome_mul` : successive errors add their syndromes.
- `PauliGroup.StabilizerGroup.syndrome_eq_iff` : equal syndromes and the centralizer.
- `PauliGroup.StabilizerGroup.syndrome_eq_iff_of_closure_eq` : testing only the generators.
- `inner_registerRepresentation_registerRepresentation_eq_zero_of_syndrome_ne` :
  different syndromes give orthogonal corrupted codewords.

## iii. Table of contents

- A. Syndrome bits
- B. Combining checks and errors
- C. Comparing syndromes
- D. Stabilizer measurements on corrupted codewords

## iv. References

* D. Gottesman, Stabilizer Codes and Quantum Error Correction, Section 3.2 (error syndromes),
  <https://arxiv.org/pdf/quant-ph/9705052#page=28>. [ref: gottesman_1997]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (stabilizer codes),
  <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.StabilizerGroup

open scoped CStarAlgebra InnerProductSpace

variable {ι : Type*} [Fintype ι] (S : StabilizerGroup ι)

/-!

## A. Syndrome bits

-/

/-- The syndrome of a Pauli error assigns a bit to every stabilizer using the binary
symplectic product. A set bit means that applying the error to a codeword changes
the stabilizer eigenvalue from +1 to −1. -/
def syndrome (e : PauliGroup ι) (p : S) : ZMod 2 :=
  p.val.zPart ⬝ᵥ e.xPart + p.val.xPart ⬝ᵥ e.zPart

lemma syndrome_apply (e : PauliGroup ι) (p : S) :
    S.syndrome e p = p.val.zPart ⬝ᵥ e.xPart + p.val.xPart ⬝ᵥ e.zPart := rfl

/-- A check has syndrome bit zero exactly when it commutes with the error. -/
lemma syndrome_apply_eq_zero_iff (e : PauliGroup ι) (p : S) :
    S.syndrome e p = 0 ↔ Commute p.val e :=
  (commute_iff _ _).symm

/-- A check has syndrome bit one exactly when it anticommutes with the error. -/
lemma syndrome_apply_eq_one_iff (e : PauliGroup ι) (p : S) :
    S.syndrome e p = 1 ↔ p.val * e = -(e * p.val) :=
  (mul_eq_neg_mul_iff _ _).symm

section SingleQubit

variable [DecidableEq ι]

/-- The syndrome bit for a Pauli X error is the stabilizer’s phase-flip component
at the affected qubit. -/
@[simp]
lemma syndrome_pauliX_apply (i : ι) (p : S) :
    S.syndrome (pauliX i) p = p.val.zPart i := by
  simp [syndrome_apply, dotProduct_single]

/-- The syndrome bit for a Pauli Z error is the stabilizer’s bit-flip component
at the affected qubit. -/
@[simp]
lemma syndrome_pauliZ_apply (i : ι) (p : S) :
    S.syndrome (pauliZ i) p = p.val.xPart i := by
  simp [syndrome_apply, dotProduct_single]

/-- The syndrome bit for a Pauli Y error is the parity of the stabilizer’s bit-flip and
phase-flip components at the affected qubit. -/
@[simp]
lemma syndrome_pauliY_apply (i : ι) (p : S) :
    S.syndrome (pauliY i) p = p.val.zPart i + p.val.xPart i := by
  simp [syndrome_apply, dotProduct_single]

end SingleQubit

/-!

## B. Combining checks and errors

-/

/-- The bit for a product of checks is the parity of their bits. -/
lemma syndrome_apply_mul (e : PauliGroup ι) (p q : S) :
    S.syndrome e (p * q) = S.syndrome e p + S.syndrome e q := by
  simp only [syndrome_apply, show (p * q).val = p.val * q.val by rfl,
    mul_xPart, mul_zPart, add_dotProduct]
  abel

/-- The identity check never detects an error. -/
@[simp]
lemma syndrome_apply_one (e : PauliGroup ι) : S.syndrome e 1 = 0 := by
  rw [syndrome_apply_eq_zero_iff]
  exact Commute.one_left _

/-- Successive Pauli errors add their syndromes bitwise modulo two. -/
lemma syndrome_mul (e f : PauliGroup ι) :
    S.syndrome (e * f) = S.syndrome e + S.syndrome f := by
  funext p
  simp only [Pi.add_apply, syndrome_apply, mul_xPart, mul_zPart, dotProduct_add]
  abel

/-- For commuting errors the total syndrome is the bitwise parity of all contributions. -/
lemma syndrome_noncommProd {κ : Type*} (s : Finset κ) (g : κ → PauliGroup ι)
    (hg : (s : Set κ).Pairwise (Function.onFun Commute g)) :
    S.syndrome (s.noncommProd g hg) = ∑ k ∈ s, S.syndrome (g k) := by
  funext p
  simp only [Finset.sum_apply, syndrome_apply, noncommProd_xPart, noncommProd_zPart,
    dotProduct_sum, Finset.sum_add_distrib]

@[simp]
lemma syndrome_inv (e : PauliGroup ι) : S.syndrome e⁻¹ = S.syndrome e := rfl

@[simp]
lemma syndrome_neg (e : PauliGroup ι) : S.syndrome (-e) = S.syndrome e := rfl

/-- A Pauli error belonging to the stabilizer group has zero syndrome. -/
lemma syndrome_eq_zero_of_mem {e : PauliGroup ι} (he : e ∈ S) : S.syndrome e = 0 := by
  funext p
  exact (S.syndrome_apply_eq_zero_iff e p).mpr (S.commute p.property he)

@[simp]
lemma syndrome_one : S.syndrome 1 = 0 := S.syndrome_eq_zero_of_mem (one_mem S)

/-- A stabilizer factor in an error cannot affect the syndrome. -/
lemma syndrome_mul_of_mem (e : PauliGroup ι) {p : PauliGroup ι} (hp : p ∈ S) :
    S.syndrome (e * p) = S.syndrome e := by
  rw [syndrome_mul, S.syndrome_eq_zero_of_mem hp, add_zero]

/-!

## C. Comparing syndromes

-/

/-- The undetected errors form the centralizer of the stabilizer group. -/
lemma syndrome_eq_zero_iff (e : PauliGroup ι) :
    S.syndrome e = 0 ↔ e ∈ Subgroup.centralizer (S : Set (PauliGroup ι)) := by
  rw [Subgroup.mem_centralizer_iff, funext_iff]
  simp only [Pi.zero_apply, syndrome_apply_eq_zero_iff, Subtype.forall]
  rfl

/-- A check misses the relative error `e⁻¹ * f` (applying `f` then undoing `e`) exactly
when the errors give the same bit for that check. -/
lemma syndrome_inv_mul_apply_eq_zero_iff (e f : PauliGroup ι) (p : S) :
    S.syndrome (e⁻¹ * f) p = 0 ↔ S.syndrome e p = S.syndrome f p := by
  rw [syndrome_mul, syndrome_inv, Pi.add_apply]
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) _ _

/-- The relative error `e⁻¹ * f` (applying `f` then undoing `e`) has zero syndrome
exactly when the two errors have the same syndrome. -/
lemma syndrome_inv_mul_eq_zero_iff (e f : PauliGroup ι) :
    S.syndrome (e⁻¹ * f) = 0 ↔ S.syndrome e = S.syndrome f := by
  simp only [funext_iff, Pi.zero_apply, syndrome_inv_mul_apply_eq_zero_iff]

/-- Two errors have the same syndrome exactly when their relative error `e⁻¹ * f`
(applying `f` then undoing `e`) commutes with every stabilizer. -/
lemma syndrome_eq_iff (e f : PauliGroup ι) :
    S.syndrome e = S.syndrome f ↔ e⁻¹ * f ∈ Subgroup.centralizer (S : Set (PauliGroup ι)) := by
  rw [← syndrome_eq_zero_iff, syndrome_inv_mul_eq_zero_iff]

/-- Two errors have the same syndrome exactly when their bits agree on a generating set
of the stabilizer group. -/
lemma syndrome_eq_iff_of_closure_eq {s : Set (PauliGroup ι)}
    (hs : Subgroup.closure s = S.toSubgroup) (e f : PauliGroup ι) :
    S.syndrome e = S.syndrome f ↔ ∀ p : S, p.val ∈ s → S.syndrome e p = S.syndrome f p := by
  refine ⟨fun h p _ => congrFun h p, fun h => ?_⟩
  rw [syndrome_eq_iff, show (S : Set (PauliGroup ι)) = ↑(Subgroup.closure s) by rw [hs]; rfl,
    Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
  intro p hp
  have hpS : p ∈ S.toSubgroup := hs ▸ Subgroup.subset_closure hp
  let q : S := ⟨p, hpS⟩
  apply (S.syndrome_apply_eq_zero_iff (e⁻¹ * f) q).mp
  exact (S.syndrome_inv_mul_apply_eq_zero_iff e f q).mpr (h q hp)

/-!

## D. Stabilizer measurements on corrupted codewords

-/

variable [DecidableEq ι] {φ ψ : 𝓗[ι → ZMod 2]} {e f : PauliGroup ι}

/-- Applying the stabilizer operator for a check with syndrome bit zero
leaves the corrupted codeword unchanged. -/
lemma registerRepresentation_apply_apply_eq_self_of_syndrome_apply_eq_zero (p : S)
    (he : S.syndrome e p = 0) (hψ : ψ ∈ S.codeSpace) :
    (registerRepresentation p.val : 𝓑(𝓗[ι → ZMod 2]))
      ((registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ) =
        (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ := by
  rw [← registerRepresentation_mul_apply, ((S.syndrome_apply_eq_zero_iff e p).mp he).eq,
    registerRepresentation_mul_apply, (S.mem_codeSpace_iff ψ).mp hψ p.val p.property]

/-- Applying the stabilizer operator for a check with syndrome bit one
multiplies the corrupted codeword by minus one. -/
lemma registerRepresentation_apply_apply_eq_neg_of_syndrome_apply_eq_one (p : S)
    (he : S.syndrome e p = 1) (hψ : ψ ∈ S.codeSpace) :
    (registerRepresentation p.val : 𝓑(𝓗[ι → ZMod 2]))
      ((registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ) =
        -((registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ) := by
  rw [← registerRepresentation_mul_apply, (S.syndrome_apply_eq_one_iff e p).mp he,
    registerRepresentation_neg, Unitary.coe_neg, IsNegApply.neg_apply,
    registerRepresentation_mul_apply, (S.mem_codeSpace_iff ψ).mp hψ p.val p.property]

/-- A Pauli error with zero syndrome preserves the code space. -/
lemma registerRepresentation_apply_mem_codeSpace_of_syndrome_eq_zero
    (h : S.syndrome e = 0) (hψ : ψ ∈ S.codeSpace) :
    (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ ∈ S.codeSpace := by
  rw [syndrome_eq_zero_iff, Subgroup.mem_centralizer_iff] at h
  exact S.registerRepresentation_apply_mem_codeSpace (fun p hp => (h p hp).symm) hψ

/-- If the candidate error `e` has the same syndrome as the actual error `f`, applying `e⁻¹`
after `f` returns the corrupted codeword to the code space. -/
lemma registerRepresentation_inv_mul_apply_mem_codeSpace_of_syndrome_eq
    (h : S.syndrome e = S.syndrome f) (hψ : ψ ∈ S.codeSpace) :
    (registerRepresentation (e⁻¹ * f) : 𝓑(𝓗[ι → ZMod 2])) ψ ∈ S.codeSpace :=
  S.registerRepresentation_apply_mem_codeSpace_of_syndrome_eq_zero
    ((S.syndrome_inv_mul_eq_zero_iff e f).mpr h) hψ

/-- A Pauli error with nonzero syndrome maps the code space into its orthogonal complement. -/
lemma inner_registerRepresentation_eq_zero_of_syndrome_ne_zero (h : S.syndrome e ≠ 0)
    (hφ : φ ∈ S.codeSpace) (hψ : ψ ∈ S.codeSpace) :
    ⟪φ, (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ⟫_ℂ = 0 := by
  rw [Ne, syndrome_eq_zero_iff, Subgroup.mem_centralizer_iff] at h
  push Not at h
  obtain ⟨p, hp, hne⟩ := h
  exact S.inner_registerRepresentation_eq_zero hp
    ((commute_or_mul_eq_neg_mul e p).resolve_left fun hc => hne hc.eq.symm) hφ hψ

/-- Errors with distinct syndromes take any two codewords to orthogonal states. -/
lemma inner_registerRepresentation_registerRepresentation_eq_zero_of_syndrome_ne
    (h : S.syndrome e ≠ S.syndrome f)
    (hφ : φ ∈ S.codeSpace) (hψ : ψ ∈ S.codeSpace) :
    ⟪(registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) φ,
      (registerRepresentation f : 𝓑(𝓗[ι → ZMod 2])) ψ⟫_ℂ = 0 := by
  have hne : S.syndrome (e⁻¹ * f) ≠ 0 := by
    rwa [Ne, syndrome_inv_mul_eq_zero_iff]
  have hi := Unitary.inner_map_map (registerRepresentation e) φ
    ((registerRepresentation (e⁻¹ * f) : 𝓑(𝓗[ι → ZMod 2])) ψ)
  rw [← registerRepresentation_mul_apply, mul_inv_cancel_left,
    S.inner_registerRepresentation_eq_zero_of_syndrome_ne_zero hne hφ hψ] at hi
  exact hi

/-- A nonzero corrupted codeword is still a codeword exactly when the syndrome vanishes. -/
lemma registerRepresentation_apply_mem_codeSpace_iff (e : PauliGroup ι)
    (hψ : ψ ∈ S.codeSpace) (hne : ψ ≠ 0) :
    (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ ∈ S.codeSpace ↔ S.syndrome e = 0 := by
  constructor
  · intro he
    by_contra h
    have hi := S.inner_registerRepresentation_eq_zero_of_syndrome_ne_zero h he hψ
    rw [Unitary.inner_map_map, inner_self_eq_zero] at hi
    exact hne hi
  · exact fun h => S.registerRepresentation_apply_mem_codeSpace_of_syndrome_eq_zero h hψ

/-- Applying `e⁻¹` after the actual error `f` returns a nonzero codeword to the code space
exactly when the candidate error `e` has the same syndrome as `f`. -/
lemma registerRepresentation_inv_mul_apply_mem_codeSpace_iff (e f : PauliGroup ι)
    (hψ : ψ ∈ S.codeSpace) (hne : ψ ≠ 0) :
    (registerRepresentation (e⁻¹ * f) : 𝓑(𝓗[ι → ZMod 2])) ψ ∈ S.codeSpace ↔
      S.syndrome e = S.syndrome f := by
  rw [S.registerRepresentation_apply_mem_codeSpace_iff _ hψ hne,
    syndrome_inv_mul_eq_zero_iff]

end QuantumMechanics.PauliGroup.StabilizerGroup
