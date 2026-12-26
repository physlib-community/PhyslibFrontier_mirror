/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.AdjointAction
public import PhyslibFrontier.Relativity.LorentzAlgebra.Coordinates
public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# Lorentz covariance of the Pauli–Lubanski vector

## i. Overview

Two observers related by a Lorentz transformation `Λ` assign a particle the four-momenta `p` and
`Λ • p`. Here we compare the Pauli–Lubanski vectors at the two four-momenta. A Lorentz generator
`X` seen by the second observer is `X` conjugated by `Λ`.

For a proper Lorentz transformation the Pauli–Lubanski vector transforms as a four-vector. An
improper transformation, such as parity, adds a minus sign. So the Pauli–Lubanski vector is a
pseudovector. The sign comes from the Levi-Civita symbol in `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ`.
Transforming all four indices of this symbol by `Λ` multiplies it by the determinant of `Λ`.

The covariance can also be read in the other direction. Conjugating a component at `p` by `Λ` gives
a combination of the components at `Λ • p`. When `Λ` lies in the little group of `p`, these are
again the components at `p`. So the little group maps the span of the components at `p` to itself.

The infinitesimal form of the covariance is the bracket of a Lorentz generator with a component of
the Pauli–Lubanski vector. The components at a fixed four-momentum close under the bracket, since
each of them annihilates the four-momentum.

## ii. Key results

- `lorentzAlgebra.minkowskiProduct_sum_smul_pauliLubanski_mulVec` : the matrix elements of the
  Pauli–Lubanski vector, contracted with a four-vector, are determinants of four four-vectors.
- `lorentzAlgebra.val_pauliLubanski_lorentzGroup_smul` : the pseudovector law for the components at
  a transformed four-momentum.
- `lorentzAlgebra.pauliLubanski_lorentzGroup_smul_of_isProper` : under proper Lorentz
  transformations the Pauli–Lubanski vector transforms as a four-vector.
- `lorentzAlgebra.mul_val_pauliLubanski_mul_inv` : the inverse law, giving a conjugated component
  in terms of the components at the transformed four-momentum.
- `lorentzAlgebra.lie_pauliLubanski` : the bracket of a Lorentz generator with the
  Pauli–Lubanski vector.
- `lorentzAlgebra.lie_pauliLubanski_pauliLubanski` : the components close under the bracket.

## iii. Table of contents

- A. Lorentz covariance
- B. Infinitesimal Lorentz covariance

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Pauli–Lubanski vector).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Definition (the definition with the
  Levi-Civita symbol, and the commutators `[J_μν, W_ρ]` and `[W_μ, W_ν]` showing that it
  transforms as a vector and that its components close under the bracket).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public section

open Matrix

namespace lorentzAlgebra

open Lorentz.Vector

/-!

## A. Lorentz covariance

-/

/-- Let `X` be the generator `∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1`, the
contraction of the Pauli–Lubanski vector at the four-momentum `p` with a four-vector `u`. For
four-vectors `v` and `w`, the Minkowski product `⟪w, X v⟫ₘ` is the determinant of the components of
`u`, `p`, `w` and `v`. -/
lemma minkowskiProduct_sum_smul_pauliLubanski_mulVec (p u w v : Lorentz.Vector 3) :
    ⟪w, ⟨(∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *ᵥ v.val⟩⟫ₘ =
      Lorentz.Vector.basis.det (Sum.elim (fun _ : Fin 1 => u) ![p, w, v]) := by
  have h0 : finSumFinEquiv.symm (0 : Fin 4) = (Sum.inl 0 : Fin 1 ⊕ Fin 3) := rfl
  have h1 : finSumFinEquiv.symm (1 : Fin 4) = (Sum.inr 0 : Fin 1 ⊕ Fin 3) := rfl
  have h2 : finSumFinEquiv.symm (2 : Fin 4) = (Sum.inr 1 : Fin 1 ⊕ Fin 3) := rfl
  have h3 : finSumFinEquiv.symm (3 : Fin 4) = (Sum.inr 2 : Fin 1 ⊕ Fin 3) := rfl
  rw [Module.Basis.det_apply, ← Matrix.det_reindex_self finSumFinEquiv]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique]
  simp [minkowskiProduct_toCoord, Fintype.sum_sum_type, Fin.sum_univ_three, mulVec, dotProduct,
    pauliLubanski_inl, pauliLubanski_inr, rotation_val, boost_val, rotationGenerator,
    boostGenerator, Module.Basis.toMatrix_apply, basis_repr_apply, Fin.succAbove, h0, h1, h2, h3]
  ring

/-- Let `X` be the generator `∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1`, the
contraction of the Pauli–Lubanski vector at the four-momentum `p` with a four-vector `u`. Let `Λ`
be a Lorentz transformation. The same contraction for `Λ • p` and `Λ • u` is the determinant of `Λ`
times `X` conjugated by `Λ`. -/
lemma sum_smul_val_pauliLubanski_lorentzGroup_smul (Λ : LorentzGroup 3) (p u : Lorentz.Vector 3) :
    ∑ μ, (minkowskiMatrix μ μ * (Λ • u) μ) • (pauliLubanski (Λ • p) μ).1 =
      Λ.1.det • (Λ.1 * (∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *
        (Λ⁻¹).1) := by
  refine Matrix.ext_iff_mulVec.2 fun v => Lorentz.Vector.mk.inj <| sub_eq_zero.1 <|
    (minkowskiProduct_eq_zero_forall_iff _).1 fun w => ?_
  rw [minkowskiProduct_symm, map_sub, sub_eq_zero]
  have hfam : (Sum.elim (fun _ => Λ • u) ![Λ • p, w, ⟨v⟩] : Fin 1 ⊕ Fin 3 → Lorentz.Vector 3) =
      fun μ => Λ • Sum.elim (fun _ : Fin 1 => u) ![p, Λ⁻¹ • w, Λ⁻¹ • ⟨v⟩] μ := by
    funext μ
    rcases μ with μ | μ
    · rfl
    · fin_cases μ <;> simp
  have hv : (⟨(Λ.1.det • (Λ.1 * (∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *
      (Λ⁻¹).1)) *ᵥ v⟩ : Lorentz.Vector 3) = Λ.1.det • Λ •
      (⟨(∑ μ, (minkowskiMatrix μ μ * u μ) • (pauliLubanski p μ).1) *ᵥ
        (Λ⁻¹ • (⟨v⟩ : Lorentz.Vector 3)).val⟩ : Lorentz.Vector 3) := by
    rw [smul_eq_mulVec, smul_eq_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  rw [minkowskiProduct_sum_smul_pauliLubanski_mulVec, hfam, basis_det_lorentzGroup_smul,
    ← minkowskiProduct_sum_smul_pauliLubanski_mulVec, hv, map_smul (minkowskiProduct w),
    smul_eq_mul, ← minkowskiProduct_invariant (Λ⁻¹ • w) _ Λ, smul_inv_smul]

/-- Let `Λ` be a Lorentz transformation and `p` a four-momentum. The component `μ` of the
Pauli–Lubanski vector at `Λ • p` is the determinant of `Λ` times the sum over `ν` of `Λ.1 μ ν`
times the component `ν` at `p` conjugated by `Λ`. The determinant makes it a pseudovector. -/
lemma val_pauliLubanski_lorentzGroup_smul (Λ : LorentzGroup 3) (p : Lorentz.Vector 3)
    (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski (Λ • p) μ).1 =
      Λ.1.det • ∑ ν, Λ.1 μ ν • (Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1) := by
  have hc (ν : Fin 1 ⊕ Fin 3) : minkowskiMatrix ν ν * (Λ⁻¹ • Lorentz.Vector.basis μ) ν =
      minkowskiMatrix μ μ * Λ.1 μ ν := by
    rw [smul_eq_sum, LorentzGroup.inv_eq_dual]
    simp only [Lorentz.Vector.basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, minkowskiMatrix.dual_apply]
    rw [← mul_assoc, ← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul, mul_comm]
  have h := sum_smul_val_pauliLubanski_lorentzGroup_smul Λ p (Λ⁻¹ • Lorentz.Vector.basis μ)
  simp only [smul_inv_smul, Lorentz.Vector.basis_apply, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc, ← smul_smul, ← Finset.smul_sum,
    Matrix.mul_smul, Matrix.smul_mul, smul_comm _ (minkowskiMatrix μ μ)] at h
  rw [smul_right_injective _ minkowskiMatrix.η_diag_ne_zero h]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Under a proper Lorentz transformation `Λ` the matrices of the Pauli–Lubanski vector at the
four-momentum `p` transform as the components of a four-vector, each conjugated by `Λ`. -/
lemma val_pauliLubanski_lorentzGroup_smul_of_isProper (Λ : LorentzGroup 3)
    (hΛ : LorentzGroup.IsProper Λ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski (Λ • p) μ).1 = ∑ ν, Λ.1 μ ν • (Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1) := by
  rw [val_pauliLubanski_lorentzGroup_smul, hΛ, one_smul]

/-- Under a proper Lorentz transformation `Λ` the Pauli–Lubanski vector at the four-momentum `p`
transforms as a four-vector of Lorentz generators, each moved by the adjoint action of `Λ`. -/
lemma pauliLubanski_lorentzGroup_smul_of_isProper (Λ : LorentzGroup 3)
    (hΛ : LorentzGroup.IsProper Λ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (Λ • p) μ = ∑ ν, Λ.1 μ ν • adjointAction Λ (pauliLubanski p ν) := by
  refine Subtype.ext ?_
  rw [val_pauliLubanski_lorentzGroup_smul_of_isProper Λ hΛ]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coe_adjointAction_apply]

/-- Conjugate the component `ν` of the Pauli–Lubanski vector at the four-momentum `p` by a Lorentz
transformation `Λ`. The result is the determinant of `Λ` times the sum over `μ` of `(Λ⁻¹).1 ν μ`
times the component `μ` at `Λ • p`. -/
lemma mul_val_pauliLubanski_mul_inv (Λ : LorentzGroup 3) (p : Lorentz.Vector 3)
    (ν : Fin 1 ⊕ Fin 3) :
    Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1 =
      Λ.1.det • ∑ μ, (Λ⁻¹).1 ν μ • (pauliLubanski (Λ • p) μ).1 := by
  have hdet : (Λ⁻¹).1.det = Λ.1.det := by
    rw [LorentzGroup.inv_eq_dual]
    exact minkowskiMatrix.det_dual _
  have h1 : Λ.1 * (Λ⁻¹).1 = 1 := by
    rw [LorentzGroup.coe_inv, LorentzGroup.subtype_mul_inv]
  conv_lhs => rw [← inv_smul_smul Λ p, val_pauliLubanski_lorentzGroup_smul, inv_inv, hdet]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, ← mul_assoc, h1,
    one_mul]
  simp only [mul_assoc, h1, mul_one]

/-- A Lorentz transformation `Λ` in the little group of the four-momentum `p` conjugates each
component of the Pauli–Lubanski vector at `p` into a combination of the components at `p`. -/
lemma mul_val_pauliLubanski_mul_inv_of_smul_eq (Λ : LorentzGroup 3) {p : Lorentz.Vector 3}
    (hΛ : Λ • p = p) (ν : Fin 1 ⊕ Fin 3) :
    Λ.1 * (pauliLubanski p ν).1 * (Λ⁻¹).1 =
      Λ.1.det • ∑ μ, (Λ⁻¹).1 ν μ • (pauliLubanski p μ).1 := by
  rw [mul_val_pauliLubanski_mul_inv, hΛ]

/-!

## B. Infinitesimal Lorentz covariance

-/

/-- Take the bracket of a Lorentz generator `X` with the component `ν` of the Pauli–Lubanski vector
at the four-momentum `p`. It is the component `ν` at the momentum change `X.1 *ᵥ p.val`, minus the
sum over `μ` of `X.1 ν μ` times the component `μ` at `p`. -/
lemma lie_pauliLubanski (X : lorentzAlgebra) (p : Lorentz.Vector 3) (ν : Fin 1 ⊕ Fin 3) :
    ⁅X, pauliLubanski p ν⁆ =
      pauliLubanski ⟨X.1 *ᵥ p.val⟩ ν - ∑ μ, X.1 ν μ • pauliLubanski p μ := by
  have hX01 := space_comps X 0 1
  have hX12 := space_comps X 1 2
  have hX20 := space_comps X 2 0
  refine eq_of_boostCoordinates_eq_of_rotationCoordinates_eq ?_ ?_
  all_goals
    simp only [boostCoordinates_lie, rotationCoordinates_lie]
    ext j
    fin_cases ν <;> fin_cases j <;>
    simp only [pauliLubanski_inl, pauliLubanski_inr, map_sub, map_add, map_smul, map_sum,
      boostCoordinates_boost, rotationCoordinates_boost, boostCoordinates_rotation,
      rotationCoordinates_rotation, Fintype.sum_sum_type, Fin.sum_univ_three] <;>
    simp [boostCoordinates_apply, rotationCoordinates_apply, basis_repr_boost, basis_repr_rotation,
      cross_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, diag_comp,
      time_comps, hX01, hX12, hX20] <;> ring

/-- A generator `X` of the little group of the four-momentum `p` turns the components of the
Pauli–Lubanski vector at `p` into combinations of each other. -/
lemma lie_pauliLubanski_of_mulVec_eq_zero {X : lorentzAlgebra} {p : Lorentz.Vector 3}
    (h : X.1 *ᵥ p.val = 0) (ν : Fin 1 ⊕ Fin 3) :
    ⁅X, pauliLubanski p ν⁆ = -∑ μ, X.1 ν μ • pauliLubanski p μ := by
  rw [lie_pauliLubanski, (val_eq_zero_iff ⟨X.1 *ᵥ p.val⟩).1 h, pauliLubanski_zero, zero_sub]

/-- The components of the Pauli–Lubanski vector at a fixed four-momentum close under the bracket. -/
lemma lie_pauliLubanski_pauliLubanski (p : Lorentz.Vector 3) (μ ν : Fin 1 ⊕ Fin 3) :
    ⁅pauliLubanski p μ, pauliLubanski p ν⁆ =
      -∑ σ, (pauliLubanski p μ).1 ν σ • pauliLubanski p σ :=
  lie_pauliLubanski_of_mulVec_eq_zero (pauliLubanski_mulVec_eq_zero p μ) ν

end lorentzAlgebra
