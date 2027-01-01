/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.Center
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.CodeSpace.Finrank
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.Syndrome
public import PhyslibFrontier.QuantumMechanics.PauliGroup.Weight
/-!

# Trivial logical Pauli operators

## i. Overview

Applying a stabilizer multiplied by a global phase changes a codeword only by that phase.
All subsequent measurement probabilities remain unchanged. We include all four Pauli phases
in the subgroup of trivial logical operators and show that each member acts by one phase
on the whole code space.

## ii. Key results

- `trivialLogicalPaulis` : the stabilizer group enlarged by global phases.
- `mem_trivialLogicalPaulis_iff` : decomposition into a phase and a stabilizer.
- `exists_registerRepresentation_apply_eq_smul_of_mem_trivialLogicalPaulis` : action on codewords.
- `trace_registerRepresentation_mul_codeSpaceProjector_eq_zero` : a Pauli operator that is not a
  stabilizer up to phase, multiplied by the code space projection, has zero trace.
- `mem_trivialLogicalPaulis_iff_exists_registerRepresentation_apply_eq_smul` : a Pauli operator
  acts on the codewords as a number exactly when it is a stabilizer up to phase.

## iii. Table of contents

- A. Stabilizers up to phase
- B. Action on codewords

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B,
  <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.StabilizerGroup

open scoped CStarAlgebra

variable {ι : Type*} [Fintype ι] (S : StabilizerGroup ι)

/-!

## A. Stabilizers up to phase

-/

/-- The subgroup of products of a global Pauli phase and a stabilizer. -/
def trivialLogicalPaulis : Subgroup (PauliGroup ι) :=
  Subgroup.center _ ⊔ S.toSubgroup

lemma mem_trivialLogicalPaulis_iff (e : PauliGroup ι) :
    e ∈ S.trivialLogicalPaulis ↔ ∃ k : ℕ, ∃ p ∈ S, imaginaryUnit ^ k * p = e := by
  rw [trivialLogicalPaulis, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨z, hz, p, hp, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_center_iff z).mp hz
    exact ⟨k, p, hp, rfl⟩
  · rintro ⟨k, p, hp, rfl⟩
    exact ⟨_, (mem_center_iff _).mpr ⟨k, rfl⟩, p, hp, rfl⟩

lemma mem_trivialLogicalPaulis_of_mem {p : PauliGroup ι} (hp : p ∈ S) :
    p ∈ S.trivialLogicalPaulis :=
  (show S.toSubgroup ≤ S.trivialLogicalPaulis from le_sup_right) hp

lemma mem_trivialLogicalPaulis_of_weight_eq_zero {e : PauliGroup ι} (h : e.weight = 0) :
    e ∈ S.trivialLogicalPaulis :=
  (show Subgroup.center _ ≤ S.trivialLogicalPaulis from le_sup_left)
    ((mem_center_iff e).mpr ((weight_eq_zero_iff e).mp h))

/-- A Pauli is a stabilizer up to phase exactly when its bit-flip and phase-flip patterns
match those of the same stabilizer. -/
lemma mem_trivialLogicalPaulis_iff_exists_mem_and_xPart_eq_and_zPart_eq (e : PauliGroup ι) :
    e ∈ S.trivialLogicalPaulis ↔ ∃ p ∈ S, e.xPart = p.xPart ∧ e.zPart = p.zPart := by
  rw [mem_trivialLogicalPaulis_iff]
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    exact ⟨p, hp, by simp [mul_xPart, pow_xPart, imaginaryUnit_xPart],
      by simp [mul_zPart, pow_zPart, imaginaryUnit_zPart]⟩
  · rintro ⟨p, hp, hx, hz⟩
    have h := (exists_imaginaryUnit_pow_iff (e * p⁻¹)).mpr (by
      rw [mul_xPart, mul_zPart, hx, hz, ← mul_xPart, ← mul_zPart, mul_inv_cancel]
      exact ⟨one_xPart, one_zPart⟩)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, p, hp, by rw [← hk, inv_mul_cancel_right]⟩

lemma syndrome_eq_zero_of_mem_trivialLogicalPaulis {e : PauliGroup ι}
    (h : e ∈ S.trivialLogicalPaulis) : S.syndrome e = 0 := by
  obtain ⟨p, hp, hx, hz⟩ :=
    (S.mem_trivialLogicalPaulis_iff_exists_mem_and_xPart_eq_and_zPart_eq e).mp h
  rw [← S.syndrome_eq_zero_of_mem hp]
  funext q
  rw [syndrome_apply, syndrome_apply, hx, hz]

/-!

## B. Action on codewords

-/

variable [DecidableEq ι]

/-- A trivial logical Pauli multiplies every codeword by the same power of `Complex.I`. -/
lemma exists_registerRepresentation_apply_eq_smul_of_mem_trivialLogicalPaulis {e : PauliGroup ι}
    (h : e ∈ S.trivialLogicalPaulis) :
    ∃ k : ℕ, ∀ ψ ∈ S.codeSpace,
      (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ = Complex.I ^ k • ψ := by
  obtain ⟨k, p, hp, rfl⟩ := (S.mem_trivialLogicalPaulis_iff e).mp h
  refine ⟨k, fun ψ hψ => ?_⟩
  rw [registerRepresentation_mul_apply, (S.mem_codeSpace_iff ψ).mp hψ p hp]
  clear h
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul, registerRepresentation_one_apply]
  | succ k ih =>
    rw [pow_succ', registerRepresentation_mul_apply, ih, registerRepresentation_imaginaryUnit,
      pow_succ', mul_smul]
    rfl

/-- The product of a Pauli operator that is not a stabilizer up to phase with the code space
projection has zero trace. -/
lemma trace_registerRepresentation_mul_codeSpaceProjector_eq_zero {e : PauliGroup ι}
    (he : e ∉ S.trivialLogicalPaulis) :
    LinearMap.trace ℂ 𝓗[ι → ZMod 2]
      ((registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])).toLinearMap *
        S.codeSpaceProjector.toLinearMap) = 0 := by
  classical
  rw [S.codeSpaceProjector_toLinearMap, mul_smul_comm, Finset.mul_sum, map_smul, map_sum,
    Finset.sum_eq_zero fun p _ => ?_, smul_zero]
  rw [← ContinuousLinearMap.toLinearMap_mul, ← Submonoid.coe_mul, ← map_mul,
    trace_registerRepresentation, trace_toMatrix, ite_eq_right]
  rintro ⟨hx, hz⟩
  exact he ((S.mem_trivialLogicalPaulis_iff_exists_mem_and_xPart_eq_and_zPart_eq e).mpr
    ⟨p.1, p.2, (add_eq_zero_iff_eq_neg.mp hx).trans (ZModModule.neg_eq_self _),
      (add_eq_zero_iff_eq_neg.mp hz).trans (ZModModule.neg_eq_self _)⟩)

/-- A Pauli operator multiplies every codeword by one common number exactly when it is a
stabilizer up to phase. -/
lemma mem_trivialLogicalPaulis_iff_exists_registerRepresentation_apply_eq_smul
    (e : PauliGroup ι) :
    e ∈ S.trivialLogicalPaulis ↔ ∃ c : ℂ, ∀ ψ ∈ S.codeSpace,
      (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])) ψ = c • ψ := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := S.exists_registerRepresentation_apply_eq_smul_of_mem_trivialLogicalPaulis h
    exact ⟨_, hk⟩
  by_contra he
  classical
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨ψ, hψ, hne⟩ := S.codeSpace.ne_bot_iff.mp S.codeSpace_ne_bot
    have h := Unitary.norm_map (registerRepresentation e) ψ
    rw [hc ψ hψ, zero_smul, norm_zero, eq_comm, norm_eq_zero] at h
    exact hne h
  have hEP : (registerRepresentation e : 𝓑(𝓗[ι → ZMod 2])).toLinearMap *
      S.codeSpaceProjector.toLinearMap = c • S.codeSpaceProjector.toLinearMap :=
    LinearMap.ext fun ψ => hc _ (S.codeSpaceProjector_apply_mem_codeSpace ψ)
  have htrace := S.trace_registerRepresentation_mul_codeSpaceProjector_eq_zero he
  rw [hEP, map_smul, S.trace_codeSpaceProjector_eq_finrank, smul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, Submodule.finrank_eq_zero] at htrace
  exact htrace.elim hc0 S.codeSpace_ne_bot

end QuantumMechanics.PauliGroup.StabilizerGroup
