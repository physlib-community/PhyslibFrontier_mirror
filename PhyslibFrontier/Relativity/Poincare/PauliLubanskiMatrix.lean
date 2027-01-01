/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardBoost
public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinFlip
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

The entries of `Λ` grow with the four-momentum, but at most linearly. So the Pauli–Lubanski
matrices grow at most linearly with the four-momentum, for every choice of `L`.

A Poincaré transformation `g` moves a four-momentum `p` of the orbit to a new one. The Wigner
element is the element of the little group of the rest momentum that `g` induces at `p`. For a
massive particle it is the Wigner rotation, in the double cover. In the induced representation it
rotates the spin state at `p` before the state is carried to the new momentum. The Pauli–Lubanski
matrices are a four-vector operator for this. At the new momentum they act on the rotated spin
state as the Lorentz part of `g` applied to the rotated Pauli–Lubanski vector at `p`.

For the standard boosts the spin is the canonical spin, and the Pauli–Lubanski vector is explicit.
Write `k⁰` for the time component of `k`, `k^i` for its spatial component `k (Sum.inr i)` and
`S_i` for the spin matrix along the axis `i`. The time component is `∑ i, k^i S_i`, the spin
along the spatial momentum. It is the length of the spatial momentum times the helicity, the spin
along the direction of motion. The
spatial component along `j` is `m c S_j` plus `k^j / (k⁰ + m c)` times the time component. For a
particle moving along the z axis, the transverse components are `m c S_x` and `m c S_y`, as at
rest. The longitudinal component is `k⁰ S_z`, stretched by the Lorentz factor `k⁰ / (m c)`.

Parity and time reversal both reverse the momentum. Parity keeps the spin, so for the standard
boosts the time component of the Pauli–Lubanski vector changes sign at the reversed momentum, and
its spatial components do not. This is what makes it a pseudovector. Time reversal also flips the
spin, by `Lorentz.Vector.spinFlip`. So it keeps the time component and reverses the spatial
components. The sign in both cases comes from the Minkowski metric `minkowskiMatrix μ μ`.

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
- `Lorentz.ISL2C.norm_toEuclideanCLM_pauliLubanskiMatrix_apply_le` : it grows at most linearly
  with the four-momentum.
- `Lorentz.ISL2C.aestronglyMeasurable_toEuclideanCLM_pauliLubanskiMatrix_apply` : it keeps
  measurable families of spin states measurable.
- `toEuclideanCLM_pauliLubanskiMatrix_momentumAction_smul_spinRepresentation_apply` :
  it is a four-vector operator for the induced representation.
- `Lorentz.ISL2C.pauliLubanskiMatrix_standardBoost_inl` : for the standard boosts its time
  component is the spin along the spatial momentum.
- `Lorentz.ISL2C.pauliLubanskiMatrix_standardBoost_inr` : for the standard boosts its spatial
  components are `m c` times the spin matrices plus a longitudinal term.
- `Lorentz.ISL2C.pauliLubanskiMatrix_standardBoost_inr_of_apply_eq_zero` : for the standard boosts
  its components transverse to the momentum are as at rest.
- `Lorentz.ISL2C.pauliLubanskiMatrix_standardBoost_inl_of_apply_eq_zero` : for motion along z its
  time component is the momentum along z times the spin matrix along z.
- `Lorentz.ISL2C.pauliLubanskiMatrix_standardBoost_inr_two_of_apply_eq_zero` : for motion along z
  its z component is the time component of the four-momentum times the spin matrix along z.
- `Lorentz.ISL2C.pauliLubanskiMatrix_standardBoost_parity_smul` : for the standard boosts,
  reversing the momentum reverses its time component and keeps its spatial components.
- `spinFlip_toEuclideanCLM_pauliLubanskiMatrix_standardBoost_parity_smul_apply` :
  for the standard boosts, time reversal keeps its time component and reverses its spatial
  components.

## iii. Table of contents

- A. The Pauli–Lubanski matrices
- B. Orthogonality to the four-momentum and the square
- C. The action on spin states
- D. Lorentz covariance
- E. The canonical spin
- F. Parity and time reversal

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (63), the
  canonical spin as the Pauli–Lubanski vector transformed back to the rest frame.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E63>. [ref: polyzou2012_spin]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 2, equation (19), the
  matrix of the rotationless boost, whose columns give the canonical Pauli–Lubanski vector.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S2.E19>. [ref: polyzou2012_spin]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, the quadratic Casimir operators of the Poincaré group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Pauli–Lubanski pseudovector, section Definition, its orthogonality to the
  four-momentum.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (13), the little-group element that a Lorentz transformation
  induces at a four-momentum. Here it is `wignerElement L g p`, for the lifted Poincaré
  transformation `g` at the four-momentum `p`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Wikipedia, Pauli–Lubanski pseudovector, section Massive fields, its square `-m² s (s + 1)` for a
  massive particle of spin `s`.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia, Pseudovector, section Details, a pseudovector as a quantity which picks up an extra
  sign under improper transformations such as parity.
  <https://en.wikipedia.org/wiki/Pseudovector#Details>. [ref: wikipedia_pseudovector]
* Wikipedia, T-symmetry, section Odd, momentum and angular momentum, spin included, as quantities
  odd under time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Odd>. [ref: wikipedia_t_symmetry]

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

/-- The Pauli–Lubanski matrix of a massive particle grows at most linearly with the four-momentum
`k` of the orbit. -/
lemma norm_toEuclideanCLM_pauliLubanskiMatrix_apply_le
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix L n (k : Vector 3) μ) v‖ ≤
      (∑ i, ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i)‖) *
        ‖(k : Vector 3)‖ * ‖v‖ := by
  have hΛ (i : Fin 3) : |m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inr i)| ≤
      ‖(k : Vector 3)‖ := by
    rw [abs_mul]
    refine (abs_mul_abs_val_apply_le_abs_timeComponent_smul_restMomentum _ μ (Sum.inr i)).trans ?_
    rw [L.toLorentzGroup_smul_eq k.2, timeComponent_eq_apply_inl_zero]
    exact abs_component_le_norm _ _
  rw [toEuclideanCLM_pauliLubanskiMatrix_apply, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ‖(k : Vector 3)‖ * (‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (lorentzAlgebra.spinMatrix n i)‖ * ‖v‖) :=
        mul_le_mul (hΛ i) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- For measurable standard Lorentz transformations, applying the Pauli–Lubanski matrix at every
four-momentum to a measurable family of spin states gives a measurable family. -/
lemma aestronglyMeasurable_toEuclideanCLM_pauliLubanskiMatrix_apply
    (hL : Measurable fun p => (L p).1) (μ : Fin 1 ⊕ Fin 3)
    {ρ : MeasureTheory.Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))}
    {F : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin (n + 1))} (hF : MeasureTheory.AEStronglyMeasurable F ρ) :
    MeasureTheory.AEStronglyMeasurable
      (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (pauliLubanskiMatrix L n (k : Vector 3) μ) (F k)) ρ := by
  have hΛ := L.aestronglyMeasurable_toLorentzGroup hL ρ
  simp only [toEuclideanCLM_pauliLubanskiMatrix_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have hΛi : Continuous fun Λ : LorentzGroup 3 =>
      ((m * c.val * Λ.1 μ (Sum.inr i) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_apply _).comp
      ((continuous_apply μ).comp continuous_subtypeVal)))
  exact (hΛi.comp_aestronglyMeasurable hΛ).smul
    ((Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (lorentzAlgebra.spinMatrix n i)).continuous.comp_aestronglyMeasurable hF)

/-!

## D. Lorentz covariance

-/

/-- The Pauli–Lubanski vector of a massive particle is a four-vector operator for the induced
representation, with the Wigner rotation of the Poincaré transformation `g` at the four-momentum
`p` acting on the spin states. -/
lemma toEuclideanCLM_pauliLubanskiMatrix_momentumAction_smul_spinRepresentation_apply
    (hm : m ≠ 0) (g : ISL2C) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (μ : Fin 1 ⊕ Fin 3)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix L n (momentumAction.smul g p) μ)
        (spinRepresentation c m n ⟨_, L.wignerElement_mem_comap_stabilizer g hp⟩ v) =
      ∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) •
        spinRepresentation c m n ⟨_, L.wignerElement_mem_comap_stabilizer g hp⟩
          (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (pauliLubanskiMatrix L n p ν) v) := by
  simp only [toEuclideanCLM_pauliLubanskiMatrix_apply, map_sum, map_smul,
    spinRepresentation_toEuclideanCLM_spinMatrix_apply (hm := hm), Finset.smul_sum, smul_smul,
    toLorentzGroup_val_apply_inr_momentumAction_smul L g p
      (littleGroupToRotations c hm ⟨_, L.wignerElement_mem_comap_stabilizer g hp⟩).2 μ]
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_smul]
  conv_lhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

/-!

## E. The canonical spin

-/

variable (hm : 0 < m) {k : Vector 3}

/-- For the standard boosts, the time component of the Pauli–Lubanski vector of a massive particle
is the spin along its spatial momentum. -/
lemma pauliLubanskiMatrix_standardBoost_inl (hk : k ∈ massShell c m) :
    pauliLubanskiMatrix (standardBoost c hm) n k (Sum.inl 0) =
      ∑ i, (k (Sum.inr i) : ℂ) • lorentzAlgebra.spinMatrix n i := by
  rw [pauliLubanskiMatrix_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toLorentzGroup_standardBoost_val_inl_inr hm hk, mul_div_cancel₀ _ (mul_pos hm c.pos).ne']

/-- For the standard boosts, each spatial component of the Pauli–Lubanski vector of a massive
particle is its mass times the speed of light times the spin along that axis, plus a term along the
spatial momentum proportional to the spin along the momentum. -/
lemma pauliLubanskiMatrix_standardBoost_inr (hk : k ∈ massShell c m) (j : Fin 3) :
    pauliLubanskiMatrix (standardBoost c hm) n k (Sum.inr j) =
      ((m * c.val : ℝ) : ℂ) • lorentzAlgebra.spinMatrix n j +
        ((k (Sum.inr j) / (k.timeComponent + m * c.val) : ℝ) : ℂ) •
          ∑ i, (k (Sum.inr i) : ℂ) • lorentzAlgebra.spinMatrix n i := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hk0 := timeComponent_pos_of_mem_massShell hk
  rw [pauliLubanskiMatrix_def, Finset.smul_sum]
  simp only [toLorentzGroup_standardBoost_val_inr_inr hm hk, mul_add, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, smul_smul]
  congr 1
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    field_simp

/-- For the standard boosts, the spatial components of the Pauli–Lubanski vector of a massive
particle transverse to its momentum are the same as at rest. -/
lemma pauliLubanskiMatrix_standardBoost_inr_of_apply_eq_zero (hk : k ∈ massShell c m) {j : Fin 3}
    (hj : k (Sum.inr j) = 0) :
    pauliLubanskiMatrix (standardBoost c hm) n k (Sum.inr j) =
      ((m * c.val : ℝ) : ℂ) • lorentzAlgebra.spinMatrix n j := by
  rw [pauliLubanskiMatrix_standardBoost_inr n hm hk, hj, zero_div, Complex.ofReal_zero, zero_smul,
    add_zero]

/-- For the standard boosts, the time component of the Pauli–Lubanski vector of a massive particle
moving along the z axis is its momentum along z times its spin along z. -/
lemma pauliLubanskiMatrix_standardBoost_inl_of_apply_eq_zero (hk : k ∈ massShell c m)
    (h0 : k (Sum.inr 0) = 0) (h1 : k (Sum.inr 1) = 0) :
    pauliLubanskiMatrix (standardBoost c hm) n k (Sum.inl 0) =
      (k (Sum.inr 2) : ℂ) • lorentzAlgebra.spinMatrix n 2 := by
  rw [pauliLubanskiMatrix_standardBoost_inl n hm hk, Fin.sum_univ_three, h0, h1]
  simp

/-- For the standard boosts, the z component of the Pauli–Lubanski vector of a massive particle
moving along the z axis is its energy divided by the speed of light times its spin along z. -/
lemma pauliLubanskiMatrix_standardBoost_inr_two_of_apply_eq_zero (hk : k ∈ massShell c m)
    (h0 : k (Sum.inr 0) = 0) (h1 : k (Sum.inr 1) = 0) :
    pauliLubanskiMatrix (standardBoost c hm) n k (Sum.inr 2) =
      (k.timeComponent : ℂ) • lorentzAlgebra.spinMatrix n 2 := by
  have hM : 0 < m * c.val := mul_pos hm c.pos
  have hk0 := timeComponent_pos_of_mem_massShell hk
  have hsq := apply_inl_zero_sq_eq_of_mem_massShell hk
  rw [Fin.sum_univ_three, h0, h1, ← timeComponent_eq_apply_inl_zero] at hsq
  rw [pauliLubanskiMatrix_standardBoost_inr n hm hk, Fin.sum_univ_three, h0, h1]
  simp only [Complex.ofReal_zero, zero_smul, zero_add, smul_smul, ← add_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  field_simp
  linear_combination -hsq

/-!

## F. Parity and time reversal

-/

/-- For the standard boosts, reversing the momentum of a massive particle reverses the time
component of its Pauli–Lubanski vector and keeps its spatial components. -/
lemma pauliLubanskiMatrix_standardBoost_parity_smul (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanskiMatrix (standardBoost c hm) n ((LorentzGroup.parity : LorentzGroup 3) • k) μ =
      ((-minkowskiMatrix μ μ : ℝ) : ℂ) • pauliLubanskiMatrix (standardBoost c hm) n k μ := by
  rw [pauliLubanskiMatrix_def, pauliLubanskiMatrix_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lorentzGroup_smul_basis_apply, ← lorentzGroup_smul_basis_apply,
    toLorentzGroup_standardBoost_parity_smul_smul_basis_inr, Lorentz.Vector.neg_apply,
    parity_smul_apply, smul_smul, ← Complex.ofReal_mul]
  congr 2
  ring

/-- For the standard boosts, time reversal keeps the time component of the Pauli–Lubanski vector of
a massive particle and reverses its spatial components. -/
lemma spinFlip_toEuclideanCLM_pauliLubanskiMatrix_standardBoost_parity_smul_apply
    (μ : Fin 1 ⊕ Fin 3) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinFlip n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix (standardBoost c hm) n
          ((LorentzGroup.parity : LorentzGroup 3) • k) μ) v) =
      ((minkowskiMatrix μ μ : ℝ) : ℂ) • Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix (standardBoost c hm) n k μ) (spinFlip n v) := by
  rw [pauliLubanskiMatrix_standardBoost_parity_smul, map_smul, _root_.smul_apply,
    LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, pauliLubanskiMatrix_def,
    spinFlip_toEuclideanCLM_sum_smul_spinMatrix_apply, _root_.smul_neg, ← _root_.neg_smul,
    ← Complex.ofReal_neg, neg_neg]

end Lorentz.ISL2C
