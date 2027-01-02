/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.Topology.Algebra.Group.Matrix
public import Physlib.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.Fermions.Weyl.Metric
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.ToHermitianMatrix
/-!

# Basic properties of `SL(2, ℂ)`

## i. Overview

Physlib's `SL(2, ℂ)` is the double cover of the restricted Lorentz group. Its matrices act on
two-component Weyl spinors. The second Pauli matrix `σ (Sum.inr 1)` is `-Complex.I` times the
spinor metric `Fermion.metricRaw`, which raises and lowers spinor indices. Its invariance under
`SL(2, ℂ)` is Physlib's `Fermion.comm_metricRaw`. We restate that invariance for the Pauli
matrix. Every matrix `A` of determinant one satisfies `A σ (Sum.inr 1) Aᵀ = σ (Sum.inr 1)`.
The proof derives it from `Fermion.comm_metricRaw`, using
`Fermion.pauliMatrix_inr_one_eq_smul_metricRaw`, so the two statements agree. Physically,
raising and lowering spinor indices commutes with Lorentz transformations.

This is used for the little group of a spacelike four-momentum along the y axis. A matrix fixes
that momentum when `A σ (Sum.inr 1) Aᴴ = σ (Sum.inr 1)`. Comparing with
`A σ (Sum.inr 1) Aᵀ = σ (Sum.inr 1)` shows that its entries are real.

We also note that `toRestrictedLorentzGroup` is `toLorentzGroup`, with values in the restricted
Lorentz group. The little group of a four-vector in `SL(2, ℂ)` consists of the matrices whose
Lorentz transformation leaves it unchanged. Such a Lorentz transformation keeps the Minkowski
product of the four-vector with any other. Conjugating by an `SL(2, ℂ)` matrix maps the little
group to the little group of the transformed four-vector. The Lorentz transformation depends
continuously on the matrix. This is needed for representations of little groups built from
Lorentz transformations, which must be continuous to be induced to the Poincaré group. The
one-particle Hilbert space integrates over the orbit of a reference momentum. There a family of
little-group matrices, one at each momentum of the orbit, is measurable when its entries are.

Finally, we write the defining property of `toLorentzGroup A` for a whole four-vector `v`. Write
`V` for the matrix `v⁰ - v⃗·σ⃗` of `v`, in Lean `Lorentz.Vector.toHermitianMatrix v`. The matrix
`A V Aᴴ` is the matrix of the Lorentz-transformed four-vector. This is the form used for the
Lorentz covariance of the Dirac gamma matrices. When the Lorentz transformation is a spatial
rotation, conjugating the Pauli matrix of a spatial axis rotates that axis. The Pauli matrices
then transform as the components of a vector. So conjugating the Pauli vector `a⃗·σ⃗` of a
three-vector rotates `a⃗`.

## ii. Key results

- `Lorentz.SL2C.mul_pauliMatrix_inr_one_mul_transpose` : every `SL(2, ℂ)` matrix keeps the second
  Pauli matrix fixed under `M ↦ A M Aᵀ`.
- `Lorentz.SL2C.coe_toRestrictedLorentzGroup` : the two maps to the Lorentz group agree.
- `Lorentz.SL2C.continuous_toLorentzGroup` : the map to the Lorentz group is continuous.
- `Lorentz.SL2C.continuous_toRestrictedLorentzGroup` : so is the map to the restricted Lorentz
  group.
- `Lorentz.SL2C.toLorentzGroup_smul_eq_of_mem_comap_stabilizer` : a little-group matrix leaves
  its four-vector unchanged.
- `Lorentz.SL2C.exists_eq_mul_of_toLorentzGroup_smul_eq` : two matrices that take a four-vector to
  the same four-vector differ by a little-group matrix.
- `Lorentz.SL2C.minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer` : a little-group
  matrix keeps the Minkowski product with its four-vector.
- `Lorentz.SL2C.mul_mul_inv_mem_comap_stabilizer` : conjugation maps little groups to little
  groups of the transformed four-vectors.
- `Lorentz.SL2C.inv_mul_mul_mem_comap_stabilizer` : conjugation by the inverse maps them back.
- `Lorentz.SL2C.toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul` : the Lorentz
  transformation of a matrix undoes that of its inverse on an orbit.
- `Lorentz.SL2C.aestronglyMeasurable_comap_stabilizer_of_measurable_coe` : a family of
  little-group matrices over an orbit is measurable when its entries are.
- `Lorentz.SL2C.mul_toHermitianMatrix_mul_conjTranspose` : `A (v⁰ - v⃗·σ⃗) Aᴴ` is the matrix
  of the transformed four-vector.
- `Lorentz.SL2C.mul_pauliMatrix_mul_conjTranspose_of_mem_rotations` : a matrix whose Lorentz
  transformation is a rotation rotates the Pauli matrices as a vector.
- `Lorentz.SL2C.mul_vectorMatrix_mul_conjTranspose_of_mem_rotations` : such a matrix rotates the
  three-vector of a Pauli vector.

## iii. Table of contents

- A. The spinor metric
- B. The restricted Lorentz group
- C. Four-vectors as Hermitian matrices

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for four-vectors written as Hermitian matrices and the action
  `M ↦ A M Aᴴ` of `SL(2, ℂ)` on them.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups PauliMatrix Matrix

/-!

## A. The spinor metric

-/

/-- Every `SL(2, ℂ)` matrix `A` keeps the second Pauli matrix fixed under `M ↦ A M Aᵀ`. The
second Pauli matrix is `-Complex.I` times Physlib's spinor metric `Fermion.metricRaw`, so this
is the Lorentz invariance of the spinor metric, `Fermion.comm_metricRaw`, written for the Pauli
matrix. -/
lemma mul_pauliMatrix_inr_one_mul_transpose (A : SL(2, ℂ)) :
    A.1 * σ (Sum.inr 1) * A.1ᵀ = σ (Sum.inr 1) := by
  have hA : A.1 * A.1⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by simp)
  rw [Fermion.pauliMatrix_inr_one_eq_smul_metricRaw, Matrix.mul_smul, Matrix.smul_mul,
    Fermion.comm_metricRaw, mul_assoc, ← Matrix.transpose_mul, hA, Matrix.transpose_one, mul_one]

/-!

## B. The restricted Lorentz group

-/

/-- The restricted Lorentz transformation of an `SL(2, ℂ)` matrix `A`, viewed as a Lorentz
transformation, is `toLorentzGroup A`. -/
lemma coe_toRestrictedLorentzGroup (A : SL(2, ℂ)) :
    (toRestrictedLorentzGroup A : LorentzGroup 3) = toLorentzGroup A := rfl

/-- The Lorentz transformation `toLorentzGroup A` depends continuously on the `SL(2, ℂ)` matrix
`A`. Each entry is half the trace of a product of Pauli matrices with `A` and its conjugate
transpose, by Physlib's `toLorentzGroup_eq_trace`. -/
lemma continuous_toLorentzGroup : Continuous toLorentzGroup := by
  refine continuous_induced_rng.mpr (continuous_pi fun μ => continuous_pi fun ν => ?_)
  have h : Continuous fun A : SL(2, ℂ) => Matrix.trace ((pauliSelfAdjoint' μ).1 *
      (A.1 * (pauliSelfAdjoint' ν).1 * A.1ᴴ)) / 2 := by
    fun_prop
  refine (Complex.continuous_re.comp h).congr fun A => ?_
  rw [Function.comp_apply, ← toLorentzGroup_eq_trace, Complex.ofReal_re, Function.comp_apply]

/-- The restricted Lorentz transformation `toRestrictedLorentzGroup A` depends continuously on the
`SL(2, ℂ)` matrix `A`, since `toLorentzGroup A` does. -/
lemma continuous_toRestrictedLorentzGroup : Continuous toRestrictedLorentzGroup :=
  continuous_induced_rng.2 continuous_toLorentzGroup

/-- An `SL(2, ℂ)` matrix `A` conjugates the little group of a four-vector `p` in `SL(2, ℂ)` into
the little group of the transformed four-vector `toLorentzGroup A • p`. If the Lorentz
transformation of `B` leaves `p` unchanged, then that of `A * B * A⁻¹` leaves
`toLorentzGroup A • p` unchanged. -/
lemma mul_mul_inv_mem_comap_stabilizer {A B : SL(2, ℂ)} {p : Lorentz.Vector 3}
    (hB : B ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      toRestrictedLorentzGroup) :
    A * B * A⁻¹ ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (toLorentzGroup A • p)).comap toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff] at hB ⊢
  rw [← coe_toRestrictedLorentzGroup, ← Subgroup.smul_def, map_mul, map_mul, mul_smul, mul_smul,
    map_inv, inv_smul_smul, hB]

/-- Conjugation `C ↦ A⁻¹ * C * A` by the inverse of an `SL(2, ℂ)` matrix `A` sends the little group
of the transformed four-vector `toLorentzGroup A • p` back into the little group of `p`. -/
lemma inv_mul_mul_mem_comap_stabilizer {A C : SL(2, ℂ)} {p : Lorentz.Vector 3}
    (hC : C ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (toLorentzGroup A • p)).comap toRestrictedLorentzGroup) :
    A⁻¹ * C * A ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff] at hC ⊢
  rw [map_mul, map_mul, mul_smul, mul_smul, Subgroup.smul_def (toRestrictedLorentzGroup A),
    coe_toRestrictedLorentzGroup, hC, ← coe_toRestrictedLorentzGroup, ← Subgroup.smul_def, map_inv,
    inv_smul_smul]

/-- The Lorentz transformation `toLorentzGroup A` of a matrix `A` in the little group of a
four-vector `p` leaves `p` unchanged. -/
lemma toLorentzGroup_smul_eq_of_mem_comap_stabilizer {A : SL(2, ℂ)} {p : Lorentz.Vector 3}
    (hA : A ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      toRestrictedLorentzGroup) :
    toLorentzGroup A • p = p := by
  rw [← coe_toRestrictedLorentzGroup, ← Subgroup.smul_def]
  exact hA

/-- Two `SL(2, ℂ)` matrices whose Lorentz transformations take a four-vector `p` to the same
four-vector `p'` differ by a matrix of the little group of `p`. -/
lemma exists_eq_mul_of_toLorentzGroup_smul_eq {A A' : SL(2, ℂ)} {p p' : Lorentz.Vector 3}
    (h : toLorentzGroup A • p = p') (h' : toLorentzGroup A' • p = p') :
    ∃ B : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap toRestrictedLorentzGroup,
      A' = A * B := by
  refine ⟨⟨A⁻¹ * A', ?_⟩, by simp⟩
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup, map_mul, map_inv, mul_smul, h', inv_smul_eq_iff]
  exact h.symm

open Lorentz.Vector in
/-- The Lorentz transformation `toLorentzGroup A` of a matrix `A` in the little group of a
four-vector `p` keeps the Minkowski product of `p` with any four-vector `q`. For a four-momentum
`p`, it keeps the Lorenz condition `⟪p, q⟫ₘ = 0` of a polarization `q`. -/
lemma minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer {A : SL(2, ℂ)}
    {p : Lorentz.Vector 3}
    (hA : A ∈ (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      toRestrictedLorentzGroup) (q : Lorentz.Vector 3) :
    ⟪p, toLorentzGroup A • q⟫ₘ = ⟪p, q⟫ₘ := by
  conv_lhs => rw [← toLorentzGroup_smul_eq_of_mem_comap_stabilizer hA]
  exact minkowskiProduct_invariant p q (toLorentzGroup A)

/-- The Lorentz transformation `toLorentzGroup A` of an `SL(2, ℂ)` matrix `A` undoes its inverse.
Let `k` be a four-vector in the orbit of `q` under the restricted Lorentz group. Then
`toLorentzGroup A` sends the four-vector `toRestrictedLorentzGroup A⁻¹ • k` back to `k`. -/
lemma toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul (A : SL(2, ℂ))
    {q : Lorentz.Vector 3} (k : MulAction.orbit (LorentzGroup.restricted 3) q) :
    toLorentzGroup A • ((toRestrictedLorentzGroup A⁻¹ • k :
      MulAction.orbit (LorentzGroup.restricted 3) q) : Lorentz.Vector 3) = k := by
  rw [← coe_toRestrictedLorentzGroup, ← Subgroup.smul_def, ← MulAction.orbit.coe_smul, map_inv,
    smul_inv_smul]

open MeasureTheory in
/-- A family of elements of the little group of `q` in `SL(2, ℂ)`, one for each four-vector on the
orbit of `q`, depends measurably on the four-vector when its matrices do. -/
lemma aestronglyMeasurable_comap_stabilizer_of_measurable_coe {q : Lorentz.Vector 3}
    {R : MulAction.orbit (LorentzGroup.restricted 3) q →
      (MulAction.stabilizer (LorentzGroup.restricted 3) q).comap toRestrictedLorentzGroup}
    (hR : Measurable fun k => ((R k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
    (μ : Measure (MulAction.orbit (LorentzGroup.restricted 3) q)) : AEStronglyMeasurable R μ := by
  have he : Topology.IsEmbedding fun A : (MulAction.stabilizer (LorentzGroup.restricted 3)
      q).comap toRestrictedLorentzGroup => ((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  have := he.isInducing.pseudoMetrizableSpace
  rw [← he.aestronglyMeasurable_comp_iff]
  exact hR.aestronglyMeasurable

/-!

## C. Four-vectors as Hermitian matrices

-/

/-- An `SL(2, ℂ)` matrix `A` sends the matrix `V` of a four-vector `v` to `A V Aᴴ`, the matrix of
the Lorentz-transformed four-vector `toLorentzGroup A • v`. -/
lemma mul_toHermitianMatrix_mul_conjTranspose (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    A.1 * Vector.toHermitianMatrix v * A.1ᴴ = Vector.toHermitianMatrix (toLorentzGroup A • v) := by
  have h (ν : Fin 1 ⊕ Fin 3) := congrArg Subtype.val (toSelfAdjointMap_basis (M := A) ν)
  simp only [toSelfAdjointMap_apply_coe, pauliBasis'_apply,
    AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul] at h
  simp only [Vector.toHermitianMatrix_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, h, Finset.smul_sum, smul_smul, Lorentz.Vector.smul_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm]

open PauliMatrix in
/-- Let `A` be an `SL(2, ℂ)` matrix whose Lorentz transformation is a spatial rotation. Then `A`
conjugates the Pauli matrix of the spatial axis `j` into the sum over the axes `i` of the entry in
row `i` and column `j` of the rotation times the Pauli matrix of the axis `i`. -/
lemma mul_pauliMatrix_mul_conjTranspose_of_mem_rotations {A : SL(2, ℂ)}
    (hA : toLorentzGroup A ∈ LorentzGroup.Rotations 3) (j : Fin 3) :
    A.1 * σ (Sum.inr j) * A.1ᴴ =
      ∑ i, ((toLorentzGroup A).1 (Sum.inr i) (Sum.inr j) : ℂ) • σ (Sum.inr i) := by
  have h := mul_toHermitianMatrix_mul_conjTranspose A (Vector.basis (Sum.inr j))
  have h0 : (toLorentzGroup A).1 (Sum.inl 0) (Sum.inr j) = 0 :=
    LorentzGroup.rotation_val_inl_inr ⟨toLorentzGroup A, hA⟩ j
  rw [Vector.toHermitianMatrix_basis, Vector.toHermitianMatrix_apply] at h
  simp only [Lorentz.Vector.smul_eq_sum, Vector.basis_apply, mul_ite, mul_one, mul_zero,
    ↓reduceIte, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, zero_smul,
    zero_add, pauliSelfAdjoint'_inr_val, Finset.sum_ite_eq, Finset.mem_univ, Fin.default_eq_zero,
    h0, Matrix.mul_neg, Matrix.neg_mul] at h
  refine neg_injective (h.trans ?_)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_neg, Complex.coe_smul]

/-- Let `A` be an `SL(2, ℂ)` matrix whose Lorentz transformation is a spatial rotation. Then `A`
conjugates the Pauli vector of a real three-vector `a` into the Pauli vector of `a` turned by the
spatial block of the rotation. -/
lemma mul_vectorMatrix_mul_conjTranspose_of_mem_rotations {A : SL(2, ℂ)}
    (hA : toLorentzGroup A ∈ LorentzGroup.Rotations 3) (a : Fin 3 → ℝ) :
    A.1 * vectorMatrix a * A.1ᴴ =
      vectorMatrix (fun i => ∑ j, (toLorentzGroup A).1 (Sum.inr i) (Sum.inr j) * a j) := by
  simp only [vectorMatrix_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_pauliMatrix_mul_conjTranspose_of_mem_rotations hA, Finset.smul_sum,
    smul_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

end SL2C

end Lorentz
