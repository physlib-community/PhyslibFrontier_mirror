/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinRep
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# The Pauli–Lubanski vector of a massive particle in the spin states

## i. Overview

A massive particle of spin `j = n / 2` has `n + 1` spin states. Its mass is `m` and `c` is the
speed of light. In the rest frame the Pauli–Lubanski vector has no time component. Its spatial
components are `m c` times the spin matrices `lorentzAlgebra.spinMatrix n i`. This is the lemma
`lorentzAlgebra.I_smul_toMatrix_homogeneousPolynomialRepresentation_pauliLubanski_restMomentum_inr`.

The standard Lorentz transformation `L k`, an element of `SL(2, ℂ)`, takes a particle from rest
to the four-momentum `k`. Its Lorentz transformation is `Λ = toLorentzGroup (L k)`. The spin state
at `k` is read in the rest frame reached by `Λ⁻¹`. So the Pauli–Lubanski vector at `k` is `Λ`
applied to the one at rest. Its component along the spacetime index `μ` is the matrix
`Lorentz.ISL2C.pauliLubanskiMatrix L n k μ`. It is the sum over the axes `i` of
`m * c.val * Λ.1 μ (Sum.inr i)` times the spin matrix along `i`. For the standard boosts
`Lorentz.ISL2C.standardBoost` the spin is the canonical spin.

These matrices are Hermitian, so they are observables. On the orbit of the rest momentum they are
orthogonal to the four-momentum in the Minkowski metric. Their Minkowski square is
`-(m c)² j (j + 1)` at every four-momentum. This is the second Casimir operator of the Poincaré
group. It gives the spin of the particle. Both facts hold because `Λ` keeps the Minkowski metric.

## ii. Key results

- `Lorentz.ISL2C.pauliLubanskiMatrix` : the Pauli–Lubanski vector in the spin states.
- `Lorentz.ISL2C.pauliLubanskiMatrix_eq_sum_toMatrix_pauliLubanski` : it is the Lorentz
  transformation of the Pauli–Lubanski vector at rest.
- `Lorentz.ISL2C.pauliLubanskiMatrix_inl_of_apply_eq_one` : at rest its time component vanishes.
- `Lorentz.ISL2C.pauliLubanskiMatrix_inr_of_apply_eq_one` : at rest its spatial components are
  `m c` times the spin matrices.
- `Lorentz.ISL2C.isHermitian_pauliLubanskiMatrix` : it is Hermitian.
- `Lorentz.ISL2C.sum_smul_pauliLubanskiMatrix_eq_zero` : it is orthogonal to the four-momentum.
- `Lorentz.ISL2C.sum_minkowskiMatrix_smul_pauliLubanskiMatrix_mul_self` : its square is
  `-(m c)² j (j + 1)`.
- `Lorentz.ISL2C.toEuclideanCLM_pauliLubanskiMatrix_apply` : it acts on a spin state through the
  spin matrices.

## iii. Table of contents

- A. The Pauli–Lubanski matrices
- B. Orthogonality to the four-momentum and the square
- C. The action on spin states

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (63), the
  canonical spin as the Pauli–Lubanski vector transformed back to the rest frame.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E63>. [ref: polyzou2012_spin]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, the quadratic Casimir operators of the Poincaré group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Pauli–Lubanski pseudovector, section Definition, its orthogonality to the
  four-momentum.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia, Pauli–Lubanski pseudovector, section Massive fields, its square `-m² s (s + 1)` for a
  massive particle of spin `s`.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MatrixGroups Complex
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}
  (L : StandardLorentzTransformation (restMomentum c m : Vector 3)) (n : ℕ)

/-!

## A. The Pauli–Lubanski matrices

-/

/-- The Pauli–Lubanski vector of a massive particle of spin `n / 2` at the four-momentum `k`, as a
matrix on its spin states. Here `m` is the mass and `c` the speed of light. The standard Lorentz
transformation `L k` carries the rest momentum to `k`. The component along the spacetime index `μ`
is a sum over the axes `i`. The term for `i` is `m * c.val` times the entry `μ, Sum.inr i` of
`toLorentzGroup (L k)`, times the spin matrix along `i`. -/
def pauliLubanskiMatrix (k : Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ i, ((m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inr i) : ℝ) : ℂ) •
    lorentzAlgebra.spinMatrix n i

lemma pauliLubanskiMatrix_def (k : Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanskiMatrix L n k μ = ∑ i, ((m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inr i) : ℝ) :
      ℂ) • lorentzAlgebra.spinMatrix n i := rfl

open lorentzAlgebra in
/-- The Pauli–Lubanski vector of a massive particle of spin `n / 2` at the four-momentum `k` is the
Pauli–Lubanski vector at rest, carried to `k` by the standard Lorentz transformation. -/
lemma pauliLubanskiMatrix_eq_sum_toMatrix_pauliLubanski (k : Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanskiMatrix L n k μ = ∑ i, (((toLorentzGroup (L k)).1 μ (Sum.inr i) : ℝ) : ℂ) •
      (I • LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
        (lorentzAlgebra.homogeneousPolynomialRepresentation n
          (lorentzAlgebra.pauliLubanski (restMomentum c m) (Sum.inr i)))) := by
  rw [pauliLubanskiMatrix_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [I_smul_toMatrix_homogeneousPolynomialRepresentation_pauliLubanski_restMomentum_inr,
    smul_smul]
  push_cast
  ring_nf

/-- At rest the time component of the Pauli–Lubanski vector vanishes. -/
lemma pauliLubanskiMatrix_inl_of_apply_eq_one {k : Vector 3} (h : L k = 1) :
    pauliLubanskiMatrix L n k (Sum.inl 0) = 0 := by
  simp [pauliLubanskiMatrix_def, h]

/-- At rest the spatial components of the Pauli–Lubanski vector of a massive particle are its mass
times the speed of light times the spin matrices. -/
lemma pauliLubanskiMatrix_inr_of_apply_eq_one {k : Vector 3} (h : L k = 1) (j : Fin 3) :
    pauliLubanskiMatrix L n k (Sum.inr j) =
      ((m * c.val : ℝ) : ℂ) • lorentzAlgebra.spinMatrix n j := by
  rw [pauliLubanskiMatrix_def, Finset.sum_eq_single j (fun i _ hi => by simp [h, Ne.symm hi])
    (by simp), h]
  simp

/-- The Pauli–Lubanski vector of a massive particle at every four-momentum `k` is Hermitian. -/
lemma isHermitian_pauliLubanskiMatrix (k : Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanskiMatrix L n k μ).IsHermitian := by
  rw [pauliLubanskiMatrix_def]
  exact isSelfAdjoint_sum _ fun i _ =>
    (lorentzAlgebra.isHermitian_spinMatrix n i).smul (Complex.conj_ofReal _)

/-!

## B. Orthogonality to the four-momentum and the square

-/

/-- The Pauli–Lubanski vector of a massive particle is orthogonal to its four-momentum in the
Minkowski metric. -/
lemma sum_smul_pauliLubanskiMatrix_eq_zero {k : Vector 3}
    (hk : k ∈ MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) • pauliLubanskiMatrix L n k μ = 0 := by
  have hkμ (μ : Fin 1 ⊕ Fin 3) : k μ = m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inl 0) := by
    have h := congrArg (fun v : Vector 3 => v μ) (L.toLorentzGroup_smul_eq hk)
    simp only [restMomentum_eq_smul_basis, smul_comm (toLorentzGroup _) (_ : ℝ) (_ : Vector 3),
      Vector.apply_smul, lorentzGroup_smul_basis_apply] at h
    exact h.symm
  simp only [pauliLubanskiMatrix_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul]
  refine smul_eq_zero_of_left ?_ _
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero, hkμ]
  have h := sum_minkowskiMatrix_mul_mul_eq' (toLorentzGroup (L k)) (Sum.inl 0) (Sum.inr i)
  rw [minkowskiMatrix.off_diag_zero (by simp)] at h
  calc _ = (m * c.val) ^ 2 * ∑ μ, minkowskiMatrix μ μ *
        ((toLorentzGroup (L k)).1 μ (Sum.inl 0) * (toLorentzGroup (L k)).1 μ (Sum.inr i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-- The Minkowski square of the Pauli–Lubanski vector of a massive particle of spin `j = n / 2` is
`-(m c)² j (j + 1)` at every four-momentum, with `m` its mass and `c` the speed of light. -/
lemma sum_minkowskiMatrix_smul_pauliLubanskiMatrix_mul_self (k : Vector 3) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) • (pauliLubanskiMatrix L n k μ * pauliLubanskiMatrix L n k μ) =
      (-((m * c.val : ℂ) ^ 2 * ((n / 2 : ℂ) * (n / 2 + 1)))) • 1 := by
  simp only [pauliLubanskiMatrix_def]
  generalize toLorentzGroup (L k) = Λ
  have hsq (μ : Fin 1 ⊕ Fin 3) :
      (∑ i, ((m * c.val * Λ.1 μ (Sum.inr i) : ℝ) : ℂ) • lorentzAlgebra.spinMatrix n i) *
        (∑ i, ((m * c.val * Λ.1 μ (Sum.inr i) : ℝ) : ℂ) • lorentzAlgebra.spinMatrix n i) =
      ∑ i, ∑ j, (((m * c.val) ^ 2 * (Λ.1 μ (Sum.inr i) * Λ.1 μ (Sum.inr j)) : ℝ) : ℂ) •
        (lorentzAlgebra.spinMatrix n i * lorentzAlgebra.spinMatrix n j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
    push_cast
    ring_nf
  simp only [hsq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hij (i j : Fin 3) : ∑ μ, (minkowskiMatrix μ μ : ℂ) *
      (((m * c.val) ^ 2 * (Λ.1 μ (Sum.inr i) * Λ.1 μ (Sum.inr j)) : ℝ) : ℂ) =
        ((m * c.val) ^ 2 * minkowskiMatrix (Sum.inr i) (Sum.inr j) : ℝ) := by
    rw [← sum_minkowskiMatrix_mul_mul_eq' Λ, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hi (i : Fin 3) : ∑ μ, ∑ j, ((minkowskiMatrix μ μ : ℂ) *
      (((m * c.val) ^ 2 * (Λ.1 μ (Sum.inr i) * Λ.1 μ (Sum.inr j)) : ℝ) : ℂ)) •
        (lorentzAlgebra.spinMatrix n i * lorentzAlgebra.spinMatrix n j) =
      (-(m * c.val : ℂ) ^ 2) • (lorentzAlgebra.spinMatrix n i * lorentzAlgebra.spinMatrix n i) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hij]
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [minkowskiMatrix.off_diag_zero (by simpa using Ne.symm hj), mul_zero,
        Complex.ofReal_zero, zero_smul]) (by simp), minkowskiMatrix.inr_i_inr_i]
    push_cast
    ring_nf
  simp only [hi]
  rw [← Finset.smul_sum, lorentzAlgebra.sum_spinMatrix_mul_self, smul_smul]
  ring_nf

/-!

## C. The action on spin states

-/

lemma toEuclideanCLM_pauliLubanskiMatrix_apply (k : Vector 3) (μ : Fin 1 ⊕ Fin 3)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (pauliLubanskiMatrix L n k μ) v =
      ∑ i, ((m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inr i) : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i) v := by
  rw [pauliLubanskiMatrix_def, map_sum]
  simp only [map_smul, sum_apply, smul_apply]

end Lorentz.ISL2C
