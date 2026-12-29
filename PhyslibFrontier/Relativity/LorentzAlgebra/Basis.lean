/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basis
public import PhyslibFrontier.Mathematics.Modules.CrossProductMatrix
/-!

# Powers of the generators, and linear maps determined by them

## i. Overview

Physlib's Lorentz algebra has the rotation generators `J_i` (`lorentzAlgebra.rotation i`) about
the `x`, `y` and `z` axes, for `i = 0, 1, 2`. The generator `J_i` acts on the plane perpendicular
to its axis as a rotation by a right angle, and annihilates the time direction and the axis.
Applying it three times is a rotation by three right angles, the opposite of one right angle on
that plane. So `J_i³ = -J_i`.

This relation is what makes the exponential `exp(θ J_i)` a rotation by the angle `θ`: every power
of `J_i` past the second is `± J_i` or `± J_i²`, so the exponential series collects into a sine and
a cosine (`lorentzAlgebra.exp_smul_rotation`).

The same holds about any axis. For a unit vector `u`, the rotation generator about `u` is
`∑ i, u i • J_i`. On space it is the cross product matrix of `u`, Physlib's
`Matrix.crossProductMatrix u`, which sends a spatial vector `v` to `u ⨯₃ v`. Its cube is again
minus itself (`lorentzAlgebra.sum_smul_rotation_pow_three`).

The boost generator `K_i` (`lorentzAlgebra.boost i`) along the axis `i` exchanges the time
direction with that axis, and annihilates the two other axes. Applying it twice gives back the
time direction and the axis, so `K_i³ = K_i`. The exponential `exp(η K_i)` then collects into a
hyperbolic sine and cosine (`lorentzAlgebra.exp_smul_boost`), the boost of rapidity `η`.

The three boost and three rotation generators form a basis of the Lorentz algebra (Physlib's
`lorentzAlgebra.basis`). So a real-linear map on the algebra is determined by its values on them.
Such a map is often written as a contraction `X_{μν} S^{μν}` of a generator `X` with a family
`S^{μν}`, as Peskin and Schroeder, section 3.2, do for Dirac spinors. Here `X_{μν}` is the entry of
`X` with its first index lowered by the Minkowski metric, which is `minkowskiMatrix μ μ * X.1 μ ν`.
For example, the Lorentz generators on Dirac spinors are `(1 / 4) X_{μν} γ^μ γ^ν`
(`lorentzAlgebra.diracRepresentation_eq_sum`). To prove such a formula it is enough to check it on
the six generators.

## ii. Key results

- `lorentzAlgebra.rotation_val_apply` : the entries of a rotation generator.
- `lorentzAlgebra.rotation_pow_three` : the cube of a rotation generator is minus the generator.
- `lorentzAlgebra.sum_smul_rotation_val` : the rotation generator about an axis is the cross
  product matrix of the axis on space.
- `lorentzAlgebra.sum_smul_rotation_pow_three` : the cube of the rotation generator about a unit
  axis is minus the generator.
- `lorentzAlgebra.boost_val_apply` : the entries of a boost generator.
- `lorentzAlgebra.boost_pow_three` : the cube of a boost generator is the generator.
- `lorentzAlgebra.eq_sum_sum_minkowskiMatrix_mul_smul_of_boost_of_rotation` : a real-linear map
  is a contraction with a family `S^{μν}` if it is so on the six generators.

## iii. Table of contents

- A. Entries and powers of the rotation generators
- B. Powers of the boost generators
- C. Linear maps determined by their values on the generators

## iv. References

* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the relation
  `K³ = -K` for the generator `K` of rotations about a unit axis).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia contributors, Lorentz transformation, subsection Lie group SO+(3,1) (the boost as
  the exponential of its generator, expanded into a hyperbolic sine and cosine).
  <https://en.wikipedia.org/wiki/Lorentz_transformation#Lie_group_SO+(3,1)>.
  [ref: wikipedia_lorentz_transformation]
* Wikipedia contributors, Lorentz group, section Lie algebra (the six generators as a basis of
  the Lorentz algebra). <https://en.wikipedia.org/wiki/Lorentz_group#Lie_algebra>.
  [ref: wikipedia_lorentz_group]
* Peskin & Schroeder, An Introduction to Quantum Field Theory, section 3.2 (a Lorentz
  transformation of Dirac spinors as a contraction `ω_{μν} S^{μν}` with the generators).
  [ref: peskin_schroeder_qft]

-/

@[expose] public section

open Matrix

namespace lorentzAlgebra

/-!

## A. Entries and powers of the rotation generators

-/

/-- The entries of the rotation generator `J_i` about the axis `i`. Write `j` and `k` for the next
two axes, `i + 1` and `i + 2`, in the cyclic order `x, y, z`. Then `J_i` is `-1` in the entry
`(j, k)` and `1` in the entry `(k, j)`, and `0` elsewhere. So it turns the axis `j` towards the
axis `k`, by the right-hand rule. -/
lemma rotation_val_apply (i : Fin 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (rotation i).1 μ ν =
      if μ = Sum.inr (i + 1) ∧ ν = Sum.inr (i + 2) then -1
      else if μ = Sum.inr (i + 2) ∧ ν = Sum.inr (i + 1) then 1 else 0 := by
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGenerator]

/-- The cube of the rotation generator `J_i` about the axis `i` is `-J_i`. On the plane
perpendicular to the axis, `J_i` is a rotation by a right angle, and it annihilates the time
direction and the axis. Applying it three times is a rotation by three right angles, the opposite
of one right angle on that plane. -/
lemma rotation_pow_three (i : Fin 3) : (rotation i).1 ^ 3 = -(rotation i).1 := by
  ext μ ν
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator]

/-- The rotation generator `∑ i, u i • J_i` about the axis `u` annihilates the time direction. On
space it is the cross product matrix of `u`, which sends a spatial vector `v` to `u ⨯₃ v`. -/
lemma sum_smul_rotation_val (u : Fin 3 → ℝ) :
    (∑ i, u i • rotation i).1 = fromBlocks 0 0 0 (crossProductMatrix u) := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_three, rotation_val_apply, -rotation_val, crossProductMatrix]

/-- For a unit vector `u`, the cube of the rotation generator `∑ i, u i • J_i` about `u` is minus
the generator, as for the rotation generators about the coordinate axes. -/
lemma sum_smul_rotation_pow_three {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, u i • rotation i).1 ^ 3 = -(∑ i, u i • rotation i).1 := by
  have h : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu
  have h3 := crossProductMatrix_pow_three u
  rw [h, pow_succ, sq] at h3
  rw [sum_smul_rotation_val, pow_succ, sq, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_neg]
  simp [h3]

/-!

## B. Powers of the boost generators

-/

/-- The entries of the boost generator `K_i` along the axis `i`: it is `1` in the two entries that
link the time direction with the axis `i`, and `0` elsewhere. -/
lemma boost_val_apply (i : Fin 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (boost i).1 μ ν = if (μ = Sum.inl 0 ∧ ν = Sum.inr i) ∨ (μ = Sum.inr i ∧ ν = Sum.inl 0) then 1
      else 0 := rfl

/-- The cube of the boost generator `K_i` along the axis `i` is `K_i` itself. The generator
exchanges the time direction with the axis `i` and annihilates the two other axes. So its square
is the identity on the time direction and the axis, and zero on the other axes. -/
lemma boost_pow_three (i : Fin 3) : (boost i).1 ^ 3 = (boost i).1 := by
  ext μ ν
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, boost_val_apply,
      -boost_val]

/-!

## C. Linear maps determined by their values on the generators

-/

/-- A real-linear map `f` on the Lorentz algebra is the contraction with a family `S μ ν` if it is
so on the six generators. The contraction of an element `X` is the sum over `μ` and `ν` of the
lowered entry `minkowskiMatrix μ μ * X.1 μ ν` times `S μ ν`. Both sides are linear in `X`, and the
boost and rotation generators form Physlib's basis `lorentzAlgebra.basis`. -/
lemma eq_sum_sum_minkowskiMatrix_mul_smul_of_boost_of_rotation {M : Type*} [AddCommGroup M]
    [Module ℝ M] (f : lorentzAlgebra →ₗ[ℝ] M) (S : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → M)
    (hboost : ∀ i, f (boost i) = ∑ μ, ∑ ν, (minkowskiMatrix μ μ * (boost i).1 μ ν) • S μ ν)
    (hrotation : ∀ i,
      f (rotation i) = ∑ μ, ∑ ν, (minkowskiMatrix μ μ * (rotation i).1 μ ν) • S μ ν)
    (X : lorentzAlgebra) :
    f X = ∑ μ, ∑ ν, (minkowskiMatrix μ μ * X.1 μ ν) • S μ ν := by
  let g : lorentzAlgebra →ₗ[ℝ] M :=
    { toFun Y := ∑ μ, ∑ ν, (minkowskiMatrix μ μ * Y.1 μ ν) • S μ ν
      map_add' Y Z := by simp [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' r Y := by simp [Finset.smul_sum, smul_smul, mul_left_comm] }
  have h : f = g := basis.ext fun ⟨k, i⟩ => by
    fin_cases k
    · simpa [g, basis_boost] using hboost i
    · simpa [g, basis_rotation] using hrotation i
  exact LinearMap.congr_fun h X

end lorentzAlgebra
