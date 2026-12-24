/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basis
public import Mathlib.LinearAlgebra.CrossProduct
public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
/-!

# Boost and rotation coordinates of the Lorentz algebra

## i. Overview

Every element `X` of the Lorentz algebra is a combination `a⃗·K⃗ + b⃗·J⃗` of the boost generators
`K_i` (`lorentzAlgebra.boost i`) and the rotation generators `J_i` (`lorentzAlgebra.rotation i`).
The three-vector `a⃗` of boost coordinates is `lorentzAlgebra.boostCoordinates X`, and the
three-vector `b⃗` of rotation coordinates is `lorentzAlgebra.rotationCoordinates X`. Both are
linear maps, read off from Physlib's `lorentzAlgebra.basis`. Together they determine the
generator, so two generators are equal once their coordinates agree.

In these coordinates the generator `X` changes a four-vector `(v⁰, v⃗)` by
`(a⃗·v⃗, v⁰ a⃗ + b⃗ × v⃗)`. The infinitesimal boost mixes time and space, and the infinitesimal
rotation turns `v⃗` about the axis `b⃗`. The bracket of two generators, with coordinates `(a⃗, b⃗)`
and `(a⃗', b⃗')`, has boost coordinates `a⃗ × b⃗' + b⃗ × a⃗'` and rotation coordinates
`b⃗ × b⃗' - a⃗ × a⃗'`. These are the commutation relations of the Lorentz algebra, in the form used
to check that a map out of it is a Lie algebra representation.

## ii. Key results

- `lorentzAlgebra.boostCoordinates` and `lorentzAlgebra.rotationCoordinates` : the boost and
  rotation coordinates of an element of the Lorentz algebra.
- `lorentzAlgebra.boostCoordinates_boost`, `lorentzAlgebra.rotationCoordinates_rotation` and
  their companions : the coordinates of the generators.
- `lorentzAlgebra.eq_of_boostCoordinates_eq_of_rotationCoordinates_eq` : the coordinates
  determine the generator.
- `lorentzAlgebra.mulVec_inl_zero` and `lorentzAlgebra.mulVec_inr` : how a generator acts on a
  four-vector, in boost and rotation coordinates.
- `lorentzAlgebra.boostCoordinates_lie` and `lorentzAlgebra.rotationCoordinates_lie` : the boost
  and rotation coordinates of a bracket.

## iii. Table of contents

- A. The boost and rotation coordinates
- B. The action on four-vectors
- C. The coordinates of a bracket

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, equation (1) (the commutation relations of the Lorentz generators, written
  with both indices `M_{μν}`; the rotations are the spatial ones and the boosts the mixed ones).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.E1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

open Matrix

namespace lorentzAlgebra

/-!

## A. The boost and rotation coordinates

-/

/-- The boost coordinates of an element of the Lorentz algebra: the three-vector `a⃗` of its
components along the boost generators `K_i` (`boost i`) in Physlib's `lorentzAlgebra.basis`. The
element is `a⃗·K⃗ + b⃗·J⃗`, with `b⃗` its rotation coordinates and `J_i` the rotation generators. -/
noncomputable def boostCoordinates : lorentzAlgebra →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i =>
    FunLike.evalLinearMap ℝ (Fin 2 × Fin 3 →₀ ℝ) (0, i) ∘ₗ basis.repr.toLinearMap

/-- The rotation coordinates of an element of the Lorentz algebra: the three-vector `b⃗` of its
components along the rotation generators `J_i` (`rotation i`) in Physlib's `lorentzAlgebra.basis`.
The element is `a⃗·K⃗ + b⃗·J⃗`, with `a⃗` its boost coordinates and `K_i` the boost generators. -/
noncomputable def rotationCoordinates : lorentzAlgebra →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i =>
    FunLike.evalLinearMap ℝ (Fin 2 × Fin 3 →₀ ℝ) (1, i) ∘ₗ basis.repr.toLinearMap

/-- The boost coordinate along the axis `i` is the coefficient of `basis (0, i)`, the boost
generator `K_i`. -/
lemma boostCoordinates_apply (X : lorentzAlgebra) (i : Fin 3) :
    boostCoordinates X i = basis.repr X (0, i) := rfl

/-- The rotation coordinate about the axis `i` is the coefficient of `basis (1, i)`, the rotation
generator `J_i`. -/
lemma rotationCoordinates_apply (X : lorentzAlgebra) (i : Fin 3) :
    rotationCoordinates X i = basis.repr X (1, i) := rfl

/-- The boost generator along the axis `i` has boost coordinate one along that axis and zero
along the others. -/
@[simp]
lemma boostCoordinates_boost (i : Fin 3) : boostCoordinates (boost i) = Pi.single i 1 := by
  ext j
  rw [boostCoordinates_apply, ← basis_boost, Module.Basis.repr_self]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The boost generators have no rotation coordinates. -/
@[simp]
lemma rotationCoordinates_boost (i : Fin 3) : rotationCoordinates (boost i) = 0 := by
  ext j
  rw [rotationCoordinates_apply, ← basis_boost, Module.Basis.repr_self]
  simp

/-- The rotation generators have no boost coordinates. -/
@[simp]
lemma boostCoordinates_rotation (i : Fin 3) : boostCoordinates (rotation i) = 0 := by
  ext j
  rw [boostCoordinates_apply, ← basis_rotation, Module.Basis.repr_self]
  simp

/-- The rotation generator about the axis `i` has rotation coordinate one about that axis and
zero about the others. -/
@[simp]
lemma rotationCoordinates_rotation (i : Fin 3) :
    rotationCoordinates (rotation i) = Pi.single i 1 := by
  ext j
  rw [rotationCoordinates_apply, ← basis_rotation, Module.Basis.repr_self]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Two elements of the Lorentz algebra with the same boost coordinates and the same rotation
coordinates are equal. -/
lemma eq_of_boostCoordinates_eq_of_rotationCoordinates_eq {X Y : lorentzAlgebra}
    (hb : boostCoordinates X = boostCoordinates Y)
    (hr : rotationCoordinates X = rotationCoordinates Y) : X = Y := by
  refine basis.ext_elem fun k => ?_
  obtain ⟨a, i⟩ := k
  fin_cases a
  · exact congrFun hb i
  · exact congrFun hr i

/-!

## B. The action on four-vectors

-/

/-- An element `X` of the Lorentz algebra changes the time component of a four-vector `v` by the
dot product of its boost coordinates with the spatial part of `v`. -/
lemma mulVec_inl_zero (X : lorentzAlgebra) (v : Lorentz.Vector 3) :
    (⟨X.1 *ᵥ v.val⟩ : Lorentz.Vector 3) (Sum.inl 0) =
      boostCoordinates X ⬝ᵥ fun i => v (Sum.inr i) := by
  simp [boostCoordinates_apply, basis_repr_boost, mulVec, dotProduct, Fintype.sum_sum_type,
    diag_comp]

/-- An element `X` of the Lorentz algebra changes the spatial part of a four-vector `v` by the
time component of `v` times the boost coordinates of `X`, plus the cross product of the rotation
coordinates of `X` with the spatial part of `v`. -/
lemma mulVec_inr (X : lorentzAlgebra) (v : Lorentz.Vector 3) :
    (fun i => (⟨X.1 *ᵥ v.val⟩ : Lorentz.Vector 3) (Sum.inr i)) =
      v (Sum.inl 0) • boostCoordinates X +
        rotationCoordinates X ⨯₃ fun i => v (Sum.inr i) := by
  have hX01 := space_comps X 0 1
  have hX12 := space_comps X 1 2
  have hX20 := space_comps X 2 0
  ext i
  simp only [boostCoordinates_apply, rotationCoordinates_apply, basis_repr_boost,
    basis_repr_rotation, Pi.add_apply, Pi.smul_apply, cross_apply]
  fin_cases i <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, diag_comp, time_comps,
      hX01, hX12, hX20] <;> ring

/-!

## C. The coordinates of a bracket

-/

/-- The boost coordinates of the bracket `⁅X, Y⁆` of two elements of the Lorentz algebra are
`a⃗ × b⃗' + b⃗ × a⃗'`. Here `a⃗` and `b⃗` are the boost and rotation coordinates of `X`, and `a⃗'`
and `b⃗'` those of `Y`. The bracket of a rotation with a boost is a boost. -/
lemma boostCoordinates_lie (X Y : lorentzAlgebra) :
    boostCoordinates ⁅X, Y⁆ =
      boostCoordinates X ⨯₃ rotationCoordinates Y +
        rotationCoordinates X ⨯₃ boostCoordinates Y := by
  have hX01 := space_comps X 0 1
  have hX12 := space_comps X 1 2
  have hX20 := space_comps X 2 0
  have hY01 := space_comps Y 0 1
  have hY12 := space_comps Y 1 2
  have hY20 := space_comps Y 2 0
  ext i
  simp only [boostCoordinates_apply, rotationCoordinates_apply,
    basis_repr_boost, basis_repr_rotation, Pi.add_apply, cross_apply]
  fin_cases i <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, diag_comp, hX01, hX12, hX20, hY01, hY12, hY20] <;> ring

/-- The rotation coordinates of the bracket `⁅X, Y⁆` of two elements of the Lorentz algebra are
`b⃗ × b⃗' - a⃗ × a⃗'`. Here `a⃗` and `b⃗` are the boost and rotation coordinates of `X`, and `a⃗'`
and `b⃗'` those of `Y`. The bracket of two rotations is a rotation, and so is the bracket of two
boosts, with the opposite sign. -/
lemma rotationCoordinates_lie (X Y : lorentzAlgebra) :
    rotationCoordinates ⁅X, Y⁆ =
      rotationCoordinates X ⨯₃ rotationCoordinates Y -
        boostCoordinates X ⨯₃ boostCoordinates Y := by
  have hX01 := space_comps X 0 1
  have hX12 := space_comps X 1 2
  have hX20 := space_comps X 2 0
  have hY01 := space_comps Y 0 1
  have hY12 := space_comps Y 1 2
  have hY20 := space_comps Y 2 0
  ext i
  simp only [boostCoordinates_apply, rotationCoordinates_apply,
    basis_repr_boost, basis_repr_rotation, Pi.sub_apply, cross_apply]
  fin_cases i <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, diag_comp, time_comps, hX01, hX12, hX20, hY01, hY12, hY20] <;> ring

end lorentzAlgebra
