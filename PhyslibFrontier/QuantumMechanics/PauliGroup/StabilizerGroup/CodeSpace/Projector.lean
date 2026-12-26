/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.CodeSpace.Basic
/-!

# The orthogonal projection onto the code space of a stabilizer code

## i. Overview

Averaging the operators of a stabilizer group gives the orthogonal projection onto its code space.
This projection is idempotent and self-adjoint, and its range is the code space.

Because every non-identity element of a stabilizer group is traceless, the trace of the code space
projection equals the dimension of the register divided by the size of the stabilizer group.

## ii. Key results

- `PauliGroup.StabilizerGroup.codeSpaceProjector` : the orthogonal projection onto the code space
  of a stabilizer code.
- `PauliGroup.StabilizerGroup.codeSpaceProjector_mul_self` : the code space projection is
  idempotent.
- `PauliGroup.StabilizerGroup.isSelfAdjoint_codeSpaceProjector` : the code space projection is
  self-adjoint.
- `PauliGroup.StabilizerGroup.range_codeSpaceProjector` : the range of the code space projection
  is the code space.
- `PauliGroup.StabilizerGroup.trace_codeSpaceProjector` : the trace of the code space projection
  equals the register dimension divided by the size of the stabilizer group.

## iii. Table of contents

- A. The code space projection
- B. The trace of the code space projection

## iv. References

* D. Gottesman, Stabilizer Codes and Quantum Error Correction, Ph.D. thesis, California Institute
  of Technology (1997), Section 3.2 (the stabilizer code space and its dimension),
  <https://ar5iv.labs.arxiv.org/html/quant-ph/9705052#Ch3.S2>. [ref: gottesman_1997]
* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the projection onto
  the code space and its trace), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics

namespace PauliGroup

namespace StabilizerGroup

open scoped CStarAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : StabilizerGroup ι)

/-!

## A. The code space projection

-/

open Classical in
/-- The orthogonal projection onto the code space of a stabilizer code, obtained by averaging the
operators of the stabilizer group. -/
noncomputable def codeSpaceProjector : 𝓑(𝓗[ι → ZMod 2]) :=
  (Nat.card S : ℂ)⁻¹ • ∑ p : S, (registerRepresentation p.1 : 𝓑(𝓗[ι → ZMod 2]))

open Classical in
/-- The code space projection is the average of the operators of the stabilizer group. -/
lemma codeSpaceProjector_eq :
    S.codeSpaceProjector =
      (Nat.card S : ℂ)⁻¹ • ∑ p : S, (registerRepresentation p.1 : 𝓑(𝓗[ι → ZMod 2])) :=
  rfl

open Classical in
/-- The action of the code space projection on a state averages the action of the operators of the
stabilizer group. -/
lemma codeSpaceProjector_apply (ψ : 𝓗[ι → ZMod 2]) :
    S.codeSpaceProjector ψ =
      (Nat.card S : ℂ)⁻¹ • ∑ p : S, (registerRepresentation p.1 : 𝓑(𝓗[ι → ZMod 2])) ψ := by
  simp [codeSpaceProjector_eq]

open Classical in
/-- As a linear map, the code space projection is the average of the linear maps of the operators
of the stabilizer group. -/
lemma codeSpaceProjector_toLinearMap :
    S.codeSpaceProjector.toLinearMap =
      (Nat.card S : ℂ)⁻¹ •
        ∑ p : S, (registerRepresentation p.1 : 𝓑(𝓗[ι → ZMod 2])).toLinearMap := by
  refine LinearMap.ext fun ψ => ?_
  simp [codeSpaceProjector_apply]

/-- The code space projection leaves every codeword unchanged. -/
lemma codeSpaceProjector_apply_of_mem_codeSpace {ψ : 𝓗[ι → ZMod 2]} (hψ : ψ ∈ S.codeSpace) :
    S.codeSpaceProjector ψ = ψ := by
  classical
  have hconst : ∀ p : S, (registerRepresentation p.1 : 𝓑(𝓗[ι → ZMod 2])) ψ = ψ :=
    fun p => S.registerRepresentation_apply_of_mem_codeSpace p.2 hψ
  rw [S.codeSpaceProjector_apply]
  simp only [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ S.natCast_natCard_ne_zero, one_smul]

/-- The code space projection maps every state of the register into the code space. -/
lemma codeSpaceProjector_apply_mem_codeSpace (ψ : 𝓗[ι → ZMod 2]) :
    S.codeSpaceProjector ψ ∈ S.codeSpace := by
  classical
  intro q hq
  rw [S.codeSpaceProjector_apply, map_smul, map_sum]
  congr 1
  simp_rw [← registerRepresentation_mul_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨q, hq⟩ : S)) _ _ (fun _ => rfl)

/-- The code space projection is idempotent. -/
lemma codeSpaceProjector_mul_self :
    S.codeSpaceProjector * S.codeSpaceProjector = S.codeSpaceProjector := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  exact S.codeSpaceProjector_apply_of_mem_codeSpace (S.codeSpaceProjector_apply_mem_codeSpace ψ)

/-- As a linear map, the code space projection is idempotent. -/
lemma isIdempotentElem_codeSpaceProjector_toLinearMap :
    IsIdempotentElem S.codeSpaceProjector.toLinearMap := by
  refine LinearMap.ext fun ψ => ?_
  exact congrArg (fun f : 𝓑(𝓗[ι → ZMod 2]) => f ψ) S.codeSpaceProjector_mul_self

/-- The code space projection is self-adjoint. -/
lemma isSelfAdjoint_codeSpaceProjector : IsSelfAdjoint S.codeSpaceProjector := by
  classical
  rw [IsSelfAdjoint, S.codeSpaceProjector_eq, star_smul, star_sum, Complex.star_def,
    map_inv₀, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  exact S.isSelfAdjoint_registerRepresentation p.2

/-- The code space projection is an orthogonal projection, meaning it is idempotent and
self-adjoint. -/
lemma isStarProjection_codeSpaceProjector : IsStarProjection S.codeSpaceProjector :=
  ⟨S.codeSpaceProjector_mul_self, S.isSelfAdjoint_codeSpaceProjector⟩

/-- The range of the code space projection is the code space. -/
lemma range_codeSpaceProjector :
    LinearMap.range S.codeSpaceProjector.toLinearMap = S.codeSpace := by
  ext ψ
  refine ⟨?_, fun hψ => ⟨ψ, S.codeSpaceProjector_apply_of_mem_codeSpace hψ⟩⟩
  rintro ⟨φ, rfl⟩
  exact S.codeSpaceProjector_apply_mem_codeSpace φ

/-- The code space projection agrees with Mathlib's orthogonal projection onto the code space. -/
lemma codeSpaceProjector_eq_starProjection :
    S.codeSpaceProjector = S.codeSpace.starProjection := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (S.codeSpaceProjector_apply_mem_codeSpace ψ) fun φ hφ => ?_).symm
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
    show ContinuousLinearMap.adjoint S.codeSpaceProjector = S.codeSpaceProjector from
      S.isSelfAdjoint_codeSpaceProjector.star_eq,
    S.codeSpaceProjector_apply_of_mem_codeSpace hφ, sub_self]

/-!

## B. The trace of the code space projection

-/

/-- The trace of the code space projection equals the dimension of the code space. -/
lemma trace_codeSpaceProjector_eq_finrank :
    LinearMap.trace ℂ 𝓗[ι → ZMod 2] S.codeSpaceProjector.toLinearMap =
      (Module.finrank ℂ S.codeSpace : ℂ) := by
  rw [← S.range_codeSpaceProjector]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr
    S.isIdempotentElem_codeSpaceProjector_toLinearMap).trace

/-- The trace of the code space projection equals 2 to the power of the number of qubits divided by
the number of elements of the stabilizer group. -/
lemma trace_codeSpaceProjector :
    LinearMap.trace ℂ 𝓗[ι → ZMod 2] S.codeSpaceProjector.toLinearMap =
      (Nat.card S : ℂ)⁻¹ * (2 ^ Fintype.card ι : ℂ) := by
  classical
  rw [S.codeSpaceProjector_toLinearMap, map_smul, map_sum, smul_eq_mul]
  congr 1
  have htr (p : S) :
      LinearMap.trace ℂ 𝓗[ι → ZMod 2]
          (registerRepresentation p.1 : 𝓑(𝓗[ι → ZMod 2])).toLinearMap =
        (toMatrix p.1).trace := by
    rw [coe_registerRepresentation, FiniteHilbertSpace.trace_toOperator]
  simp_rw [htr]
  rw [Finset.sum_eq_single (1 : S)]
  · exact trace_toMatrix_one
  · intro p _ hp
    rw [trace_toMatrix]
    split_ifs with h
    · exact absurd (Subtype.ext (S.eq_one_of_xPart_eq_zero_of_zPart_eq_zero p.2 h.1 h.2)) hp
    · rfl
  · simp

end StabilizerGroup

end PauliGroup

end QuantumMechanics
