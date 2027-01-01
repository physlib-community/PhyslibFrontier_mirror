/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.CodeSpace.Projector
/-!

# Detectable errors of a stabilizer code

## i. Overview

Let `P` be the projection onto the code space. A code detects an error `A` when `P A P` is a
multiple of `P`. After projecting back onto the code space, the error has then done the same thing
to every codeword, so it has learnt nothing about the encoded information and has not changed it.

The quantum error correction conditions of Knill and Laflamme ask that `E† F` is detectable for
any two errors `E` and `F` that are to be corrected.

## ii. Key results

- `PauliGroup.StabilizerGroup.detectableErrors` : the errors that a stabilizer code detects.
- `PauliGroup.StabilizerGroup.mem_detectableErrors_iff_exists_forall_inner_eq` : an error is
  detectable when its matrix elements between codewords are a multiple of their overlaps.

## iii. Table of contents

- A. Detectable errors
- B. Matrix elements between codewords

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the quantum error
  correction conditions), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.3
  (theory of quantum error correction). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.StabilizerGroup

open scoped CStarAlgebra InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : StabilizerGroup ι)

/-!

## A. Detectable errors

-/

/-- The errors that a stabilizer code detects are the operators that act as a number between the
projections onto the code space. -/
noncomputable def detectableErrors : Submodule ℂ 𝓑(𝓗[ι → ZMod 2]) where
  carrier := {A | ∃ c : ℂ,
    S.codeSpaceProjector * A * S.codeSpaceProjector = c • S.codeSpaceProjector}
  add_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [mul_add, add_mul, ha, hb]; exact (add_smul a b S.codeSpaceProjector).symm⟩
  zero_mem' := ⟨0, by rw [mul_zero, zero_mul]; exact (zero_smul ℂ S.codeSpaceProjector).symm⟩
  smul_mem' := by
    rintro c A ⟨a, ha⟩
    exact ⟨c * a, by rw [mul_smul_comm, smul_mul_assoc, ha, smul_smul]⟩

lemma mem_detectableErrors_iff (A : 𝓑(𝓗[ι → ZMod 2])) :
    A ∈ S.detectableErrors ↔ ∃ c : ℂ,
      S.codeSpaceProjector * A * S.codeSpaceProjector = c • S.codeSpaceProjector :=
  Iff.rfl

/-- Doing nothing is a detectable error. -/
lemma one_mem_detectableErrors : 1 ∈ S.detectableErrors :=
  ⟨1, by rw [mul_one, S.codeSpaceProjector_mul_self, one_smul]⟩

/-!

## B. Matrix elements between codewords

-/

/-- An error is detectable exactly when its matrix elements between codewords are one common
multiple of the overlaps of the codewords. -/
lemma mem_detectableErrors_iff_exists_forall_inner_eq (A : 𝓑(𝓗[ι → ZMod 2])) :
    A ∈ S.detectableErrors ↔ ∃ c : ℂ, ∀ φ ∈ S.codeSpace, ∀ ψ ∈ S.codeSpace,
      ⟪φ, A ψ⟫_ℂ = c * ⟪φ, ψ⟫_ℂ := by
  have hsymm (x y : 𝓗[ι → ZMod 2]) :
      ⟪S.codeSpaceProjector x, y⟫_ℂ = ⟪x, S.codeSpaceProjector y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.isSelfAdjoint_codeSpaceProjector x y
  have hP {ψ : 𝓗[ι → ZMod 2]} (hψ : ψ ∈ S.codeSpace) :=
    S.codeSpaceProjector_apply_of_mem_codeSpace hψ
  refine exists_congr fun c => ⟨fun h φ hφ ψ hψ => ?_, fun h => ?_⟩
  · have hψ' := congrArg (fun f : 𝓑(𝓗[ι → ZMod 2]) => f ψ) h
    simp only [mul_apply_eq_comp, IsSMulApply.smul_apply] at hψ'
    rw [hP hψ] at hψ'
    conv_lhs => rw [← hP hφ]
    rw [hsymm, hψ', inner_smul_right]
  · refine ContinuousLinearMap.ext fun ψ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, IsSMulApply.smul_apply]
    have hmem := S.codeSpaceProjector_apply_mem_codeSpace
    refine S.eq_smul_of_forall_inner_eq (hmem _) (hmem ψ) fun φ hφ => ?_
    rw [← hsymm, hP hφ]
    exact h φ hφ _ (hmem ψ)

/-- The adjoint of a detectable error is detectable. -/
lemma star_mem_detectableErrors {A : 𝓑(𝓗[ι → ZMod 2])} (hA : A ∈ S.detectableErrors) :
    star A ∈ S.detectableErrors := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨star c, ?_⟩
  have h := congrArg star hc
  rwa [star_mul, star_mul, star_smul, S.isSelfAdjoint_codeSpaceProjector.star_eq,
    ← mul_assoc] at h

end QuantumMechanics.PauliGroup.StabilizerGroup
