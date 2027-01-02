/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
/-!

# The Lorentz group in components

## i. Overview

A Lorentz transformation preserves the Minkowski metric. Physlib states this as a matrix
identity, `LorentzGroup.mul_minkowskiMatrix_mul_transpose`. Since the Minkowski matrix is
diagonal, the identity has a short form in components. It is a sum over one index, with the
diagonal entry of the Minkowski matrix as the weight. This is the form that appears when the chain
rule is applied twice to a field composed with a Lorentz transformation, as for the d'Alembertian.
The same identities bound every entry of the matrix by its time-time entry in absolute value.
For a boost this entry is the Lorentz factor, so no entry of a boost grows faster than its
Lorentz factor.

The little group of a four-momentum along a basis vector consists of the Lorentz transformations
fixing that basis vector. A Lorentz transformation fixes a basis vector exactly when the
corresponding column of its matrix is that of the identity matrix. Its inverse then fixes the
basis vector too. Since the inverse matrix is the transpose up to the signs of the Minkowski
metric, the corresponding row of the matrix is also that of the identity matrix.

The columns of the matrix of a Lorentz transformation are the images of the basis vectors. So a
Lorentz transformation is determined by its action on Lorentz vectors, and the action is faithful.
The transformed four-vector depends continuously on the Lorentz transformation and on the
four-vector. This is needed for the continuity of the representations of the Poincaré group.

The parity transformation `LorentzGroup.parity` of Physlib reverses the spatial components of a
four-vector and keeps its time component. Its matrix is the Minkowski matrix. It fixes every
four-vector along the time axis, such as the four-momentum of a particle at rest. Applied twice it
gives the identity. In a Minkowski product it can be moved from one four-vector to the other.

## ii. Key results

- `LorentzGroup.sum_minkowskiMatrix_mul_mul_eq` : the components of a Lorentz transformation,
  weighted by the diagonal of the Minkowski matrix, reproduce the Minkowski matrix.
- `LorentzGroup.sum_minkowskiMatrix_mul_mul_eq'` : the same for the columns of a Lorentz
  transformation.
- `LorentzGroup.abs_val_apply_le_abs_val_inl_inl` : every entry of a Lorentz transformation is at
  most its time-time entry in absolute value.
- `LorentzGroup.smul_basis_eq_basis_iff` : a Lorentz transformation fixes a basis vector exactly
  when the corresponding column of its matrix equals that of the identity matrix.
- `LorentzGroup.val_apply_eq_of_smul_basis_eq` : the corresponding row of its matrix then equals
  that of the identity matrix too.
- `LorentzGroup.instFaithfulSMulVector` : a Lorentz transformation is determined by its action on
  Lorentz vectors.
- `LorentzGroup.instContinuousSMulVector` : the transformed four-vector depends continuously on
  the Lorentz transformation and the four-vector.
- `LorentzGroup.parity_smul_apply` : parity multiplies each component of a four-vector by the
  diagonal entry of the Minkowski matrix.
- `LorentzGroup.ofReal_parity_smul_apply` : the same for the components read as complex numbers.
- `LorentzGroup.parity_smul_basis_inl` : parity fixes the time axis.
- `LorentzGroup.parity_mul_parity` : parity applied twice is the identity.
- `LorentzGroup.spatialPart_parity_smul` : parity reverses the spatial part of a four-vector.
- `LorentzGroup.minkowskiProduct_parity_smul_left` : parity moves from one four-vector of a
  Minkowski product to the other.

## iii. Table of contents

- A. The Minkowski metric in components
- B. Lorentz transformations fixing a basis vector
- C. The action on Lorentz vectors
- D. Parity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, the Lorentz group as the group preserving the Minkowski metric.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Parity (physics), the introduction, for parity as the flip of the sign
  of the three spatial coordinates. <https://en.wikipedia.org/wiki/Parity_(physics)>.
  [ref: wikipedia_parity_physics]

-/

@[expose] public section

namespace LorentzGroup

variable {d : ℕ}

/-!

## A. The Minkowski metric in components

-/

/-- A Lorentz transformation `Λ` preserves the Minkowski metric, written in components. The sum
over `μ` of `minkowskiMatrix μ μ` times the entries `Λ.1 ν μ` and `Λ.1 ρ μ` is the entry
`minkowskiMatrix ν ρ`. -/
lemma sum_minkowskiMatrix_mul_mul_eq (Λ : LorentzGroup d) (ν ρ : Fin 1 ⊕ Fin d) :
    ∑ μ, minkowskiMatrix μ μ * (Λ.1 ν μ * Λ.1 ρ μ) = minkowskiMatrix ν ρ := by
  rw [← congrFun (congrFun (mul_minkowskiMatrix_mul_transpose (Λ := Λ)) ν) ρ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single μ (fun κ _ h => by
    rw [minkowskiMatrix.off_diag_zero h, mul_zero]) (by simp), Matrix.transpose_apply]
  ring

/-- A Lorentz transformation preserves the Minkowski metric, written with the columns of its
matrix. -/
lemma sum_minkowskiMatrix_mul_mul_eq' (Λ : LorentzGroup d) (ν ρ : Fin 1 ⊕ Fin d) :
    ∑ μ, minkowskiMatrix μ μ * (Λ.1 μ ν * Λ.1 μ ρ) = minkowskiMatrix ν ρ := by
  simpa only [transpose_val, Matrix.transpose_apply] using
    sum_minkowskiMatrix_mul_mul_eq (transpose Λ) ν ρ

/-- Every entry `Λ.1 μ ν` of the matrix of a Lorentz transformation `Λ` is at most, in absolute
value, its time-time entry `Λ.1 (Sum.inl 0) (Sum.inl 0)`. -/
lemma abs_val_apply_le_abs_val_inl_inl (Λ : LorentzGroup d) (μ ν : Fin 1 ⊕ Fin d) :
    |Λ.1 μ ν| ≤ |Λ.1 (Sum.inl 0) (Sum.inl 0)| := by
  have hrow := sum_minkowskiMatrix_mul_mul_eq Λ (Sum.inl 0) (Sum.inl 0)
  have hcol (κ : Fin 1 ⊕ Fin d) := sum_minkowskiMatrix_mul_mul_eq (transpose Λ) κ κ
  simp only [transpose_val, Matrix.transpose_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, minkowskiMatrix.inl_0_inl_0,
    minkowskiMatrix.inr_i_inr_i, one_mul, neg_one_mul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at hrow hcol
  have hle (f : Fin d → ℝ) (i : Fin d) : f i * f i ≤ ∑ j, f j * f j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (f j)) (Finset.mem_univ i)
  rw [← sq_le_sq]
  rcases μ with μ | j <;> rcases ν with ν | i
  · rw [Fin.fin_one_eq_zero μ, Fin.fin_one_eq_zero ν]
  · rw [Fin.fin_one_eq_zero μ]
    have := hle (fun j => Λ.1 (Sum.inl 0) (Sum.inr j)) i
    nlinarith
  · rw [Fin.fin_one_eq_zero ν]
    have h0 := hcol (Sum.inl 0)
    simp only [minkowskiMatrix.inl_0_inl_0] at h0
    have := hle (fun j => Λ.1 (Sum.inr j) (Sum.inl 0)) j
    nlinarith
  · have hi := hcol (Sum.inr i)
    simp only [minkowskiMatrix.inr_i_inr_i] at hi
    have h1 := hle (fun j => Λ.1 (Sum.inr j) (Sum.inr i)) j
    have h2 := hle (fun j => Λ.1 (Sum.inl 0) (Sum.inr j)) i
    nlinarith

/-!

## B. Lorentz transformations fixing a basis vector

-/

open Lorentz.Vector

/-- A Lorentz transformation fixes a time or space basis vector exactly when the corresponding
column of its matrix equals that of the identity. -/
lemma smul_basis_eq_basis_iff (ν : Fin 1 ⊕ Fin d) (Λ : LorentzGroup d) :
    Λ • basis ν = basis ν ↔ ∀ μ, Λ.1 μ ν = if ν = μ then 1 else 0 := by
  constructor
  · intro h μ
    simpa [smul_eq_sum, basis_apply] using congrArg (fun p : Lorentz.Vector d => p μ) h
  · intro h
    ext μ
    simp [smul_eq_sum, basis_apply, h]

/-- A Lorentz transformation that fixes a time or space basis vector also has the corresponding
row of its matrix equal to that of the identity. -/
lemma val_apply_eq_of_smul_basis_eq (ν : Fin 1 ⊕ Fin d) (Λ : LorentzGroup d)
    (h : Λ • basis ν = basis ν) (μ : Fin 1 ⊕ Fin d) :
    Λ.1 ν μ = if ν = μ then 1 else 0 := by
  have hinv : Λ⁻¹ • basis ν = basis ν := by
    conv_lhs => rw [← h]
    exact inv_smul_smul Λ _
  have hμ := (smul_basis_eq_basis_iff ν Λ⁻¹).1 hinv μ
  simp only [inv_eq_dual, minkowskiMatrix.dual_apply] at hμ
  have key : Λ.1 ν μ = minkowskiMatrix μ μ * (minkowskiMatrix μ μ * Λ.1 ν μ *
      minkowskiMatrix ν ν) * minkowskiMatrix ν ν := by
    linear_combination (-(Λ.1 ν μ) * minkowskiMatrix ν ν * minkowskiMatrix ν ν) *
      minkowskiMatrix.η_apply_mul_η_apply_diag μ -
      Λ.1 ν μ * minkowskiMatrix.η_apply_mul_η_apply_diag ν
  rw [key, hμ]
  split_ifs with hνμ
  · subst hνμ
    rw [mul_one, minkowskiMatrix.η_apply_mul_η_apply_diag]
  · simp

/-!

## C. The action on Lorentz vectors

-/

/-- Two Lorentz transformations that act in the same way on every Lorentz vector are equal. -/
instance instFaithfulSMulVector : FaithfulSMul (LorentzGroup d) (Lorentz.Vector d) where
  eq_of_smul_eq_smul {Λ Λ'} h := Subtype.ext <| Matrix.ext fun μ ν => by
    simpa [smul_eq_sum, basis_apply] using
      congrArg (fun p : Lorentz.Vector d => p μ) (h (basis ν))

/-- The transformed four-vector `Λ • v` depends continuously on the Lorentz transformation `Λ`
and the four-vector `v` together. -/
instance instContinuousSMulVector : ContinuousSMul (LorentzGroup d) (Lorentz.Vector d) where
  continuous_smul := by
    refine continuous_of_apply _ fun μ => ?_
    simp only [smul_eq_sum]
    refine continuous_finsetSum _ fun ν _ => ?_
    have hΛ : Continuous fun Λ : LorentzGroup d => Λ.1 μ ν :=
      (continuous_apply ν).comp ((continuous_apply μ).comp continuous_subtypeVal)
    exact (hΛ.comp continuous_fst).mul ((coordCLM ν).continuous.comp continuous_snd)

/-!

## D. Parity

-/

/-- The matrix of the parity transformation is the Minkowski matrix. -/
lemma val_parity : (parity : LorentzGroup d).1 = minkowskiMatrix := rfl

/-- Parity multiplies the component `μ` of a four-vector `v` by the diagonal entry
`minkowskiMatrix μ μ`. So it keeps the time component and reverses the spatial components. -/
lemma parity_smul_apply (v : Lorentz.Vector d) (μ : Fin 1 ⊕ Fin d) :
    ((parity : LorentzGroup d) • v) μ = minkowskiMatrix μ μ * v μ := by
  rw [smul_eq_sum, val_parity, Finset.sum_eq_single μ (fun ν _ h => by
    rw [minkowskiMatrix.off_diag_zero (Ne.symm h), zero_mul]) (by simp)]

/-- Parity multiplies each component of a four-vector by the diagonal entry of the Minkowski
matrix, also when the components are read as complex numbers. -/
lemma ofReal_parity_smul_apply (v : Lorentz.Vector d) (μ : Fin 1 ⊕ Fin d) :
    ((((parity : LorentzGroup d) • v) μ : ℝ) : ℂ) = (minkowskiMatrix μ μ : ℂ) * (v μ : ℂ) := by
  rw [parity_smul_apply, Complex.ofReal_mul]

/-- Parity fixes the basis four-vector along the time axis. -/
lemma parity_smul_basis_inl :
    (parity : LorentzGroup d) • (basis (Sum.inl 0) : Lorentz.Vector d) = basis (Sum.inl 0) := by
  ext μ
  rw [parity_smul_apply, basis_apply]
  split_ifs with h
  · subst h
    rw [minkowskiMatrix.inl_0_inl_0, mul_one]
  · rw [mul_zero]

/-- Parity reverses each basis four-vector along a spatial axis. -/
lemma parity_smul_basis_inr (i : Fin d) :
    (parity : LorentzGroup d) • (basis (Sum.inr i) : Lorentz.Vector d) = -basis (Sum.inr i) := by
  ext μ
  rw [parity_smul_apply, Lorentz.Vector.neg_apply, basis_apply]
  split_ifs with h
  · subst h
    rw [minkowskiMatrix.inr_i_inr_i, neg_one_mul]
  · rw [mul_zero, neg_zero]

/-- Applying parity twice gives the identity. -/
lemma parity_mul_parity : (parity : LorentzGroup d) * parity = 1 :=
  Subtype.ext minkowskiMatrix.sq

/-- Reversing the spatial components of a four-vector twice gives it back. -/
lemma parity_smul_parity_smul (v : Lorentz.Vector d) :
    (parity : LorentzGroup d) • (parity : LorentzGroup d) • v = v := by
  rw [smul_smul, parity_mul_parity, one_smul]

/-- Parity keeps the time component of a four-vector. -/
lemma timeComponent_parity_smul (v : Lorentz.Vector d) :
    ((parity : LorentzGroup d) • v).timeComponent = v.timeComponent := by
  rw [Lorentz.Vector.timeComponent, parity_smul_apply, minkowskiMatrix.inl_0_inl_0, one_mul]

/-- Parity reverses the spatial part of a four-vector. -/
lemma spatialPart_parity_smul (v : Lorentz.Vector d) :
    ((parity : LorentzGroup d) • v).spatialPart = -v.spatialPart := by
  ext i
  rw [Lorentz.Vector.spatialPart_apply_eq_toCoord, parity_smul_apply,
    minkowskiMatrix.inr_i_inr_i, PiLp.neg_apply, Lorentz.Vector.spatialPart_apply_eq_toCoord,
    neg_one_mul]

open scoped Lorentz.Vector in
/-- Reversing the spatial components of the first four-vector in a Minkowski product is the same
as reversing those of the second. -/
lemma minkowskiProduct_parity_smul_left (u v : Lorentz.Vector d) :
    ⟪(parity : LorentzGroup d) • u, v⟫ₘ = ⟪u, (parity : LorentzGroup d) • v⟫ₘ := by
  conv_lhs => rw [← parity_smul_parity_smul v]
  rw [Lorentz.Vector.minkowskiProduct_invariant]

end LorentzGroup
