/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
/-!

# The massless little group as a semidirect product

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` is
built from two kinds of elements. The null rotations (`Lorentz.Vector.nullRotation`) play the role
of the translations of the plane transverse to the motion, labelled by a complex number `z`. The
axial rotations (`Lorentz.Vector.axialRotation`) lift the rotations about the direction of motion,
labelled by a phase `w` on the unit circle.

In this module we put the two together. The lifted little group is the semidirect product of the
complex numbers, under addition, and the unit circle. A phase `w` acts on the complex numbers by
`z ↦ w ^ 2 * z`, as the axial rotation of phase `w` acts on the null rotations by conjugation. The
pair `(z, w)` corresponds to the null rotation by `z` after the axial rotation of phase `w`. The
second entry of the pair is the helicity phase (`Lorentz.Vector.helicityPhase`).

For `w = exp(i θ / 2)` the action `z ↦ w ^ 2 * z` rotates `z` by the angle `θ`. So this semidirect
product is a double cover of the Euclidean group `ISO(2)` of the plane, in which `w` and `-w` give
the same rotation. This is the precise form of the statement that the massless little group is
`ISO(2)`. Wigner's classification of massless particles is the classification of the unitary
representations of this group: the helicity representations, where the translations `z` act
trivially, and the continuous-spin representations, where they do not.

## ii. Key results

- `Lorentz.Vector.masslessLittleGroupEquiv` : the lifted massless little group is the semidirect
  product of the complex numbers and the circle, under the action
  `Lorentz.Vector.axialRotationAction`, `z ↦ w ^ 2 * z`.
- `Lorentz.Vector.helicityPhase_masslessLittleGroupEquiv` : under this identification, the
  helicity phase is the circle part of the pair.

## iii. Table of contents

- A. The identification with the semidirect product
- B. The helicity phase and the semidirect product

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the massless little group as the Euclidean group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity and infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 193. The little group of a null four-momentum is shown to be
  isomorphic to the two-dimensional Euclidean group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, pp. 197–198, the representations of the two-dimensional Euclidean
  group. They fall into two cases, in which the translations of this group act trivially or do
  not.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The identification with the semidirect product

-/

/-- The lifted little group of a massless particle of nonzero energy `E` moving along the z axis,
with `c` the speed of light, is the semidirect product of the complex numbers and the unit circle.
The pair `(z, w)` is sent to the null rotation by `z` after the axial rotation of phase `w`. The
inverse sends a little-group element `A` with helicity phase `w` to the pair
`(A.1.1 1 0 * w, w)`, where `A.1.1 1 0` is the lower-left entry of its matrix. This is the
double cover of the Euclidean group `ISO(2)` of the plane transverse to the motion. Wigner, 1939,
section 6, part D, identified the massless little group with this Euclidean group. -/
noncomputable def masslessLittleGroupEquiv (c : SpeedOfLight) (hE : E ≠ 0) :
    Multiplicative ℂ ⋊[axialRotationAction] Circle ≃*
      (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
        toRestrictedLorentzGroup where
  toFun x := nullRotation c hE x.left.toAdd * axialRotation c hE x.right
  invFun A := ⟨.ofAdd (A.1.1 1 0 * helicityPhase c hE A), helicityPhase c hE A⟩
  left_inv x := by
    have hx : starRingEnd ℂ x.right * x.right = 1 := by
      rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    refine SemidirectProduct.ext ?_ (by simp)
    simp [mul_assoc, hx]
  right_inv A := by
    obtain ⟨w, y, -, h⟩ := (mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE A.1).mp A.2
    have hww : starRingEnd ℂ w * w = 1 := by
      simpa [h] using conj_helicityPhase_mul_helicityPhase hE A
    refine Subtype.ext (Subtype.ext ?_)
    rw [nullRotation_mul_axialRotation_val, h]
    simp only [helicityPhase_apply, h, toAdd_ofAdd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination y * hww
  map_mul' x y := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      axialRotationAction_apply, toAdd_ofAdd, nullRotation_add, map_mul,
      ← axialRotation_mul_nullRotation_mul_inv hE]
    group

/-- The pair `(z, w)` corresponds to the null rotation by `z` after the axial rotation of phase
`w`. -/
@[simp]
lemma masslessLittleGroupEquiv_apply (hE : E ≠ 0)
    (x : Multiplicative ℂ ⋊[axialRotationAction] Circle) :
    masslessLittleGroupEquiv c hE x = nullRotation c hE x.left.toAdd * axialRotation c hE x.right :=
  rfl

/-- A little-group element `A` corresponds to the pair `(A.1.1 1 0 * w, w)`, where
`w = helicityPhase c hE A` is its helicity phase and `A.1.1 1 0` is the lower-left entry of its
matrix. -/
@[simp]
lemma masslessLittleGroupEquiv_symm_apply (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    (masslessLittleGroupEquiv c hE).symm A =
      ⟨.ofAdd (A.1.1 1 0 * helicityPhase c hE A), helicityPhase c hE A⟩ :=
  rfl

/-- The complex numbers of the semidirect product correspond to the null rotations. -/
lemma masslessLittleGroupEquiv_inl (hE : E ≠ 0) (z : Multiplicative ℂ) :
    masslessLittleGroupEquiv c hE (SemidirectProduct.inl z) = nullRotation c hE z.toAdd := by
  simp

/-- The phases of the semidirect product correspond to the axial rotations. -/
lemma masslessLittleGroupEquiv_inr (hE : E ≠ 0) (w : Circle) :
    masslessLittleGroupEquiv c hE (SemidirectProduct.inr w) = axialRotation c hE w := by
  simp

/-!

## B. The helicity phase and the semidirect product

-/

/-- The helicity phase of the little-group element corresponding to the pair `(z, w)` is `w`. So
the helicity phase is the projection of the semidirect product onto the circle, and the null
rotations are its kernel. -/
lemma helicityPhase_masslessLittleGroupEquiv (hE : E ≠ 0)
    (x : Multiplicative ℂ ⋊[axialRotationAction] Circle) :
    helicityPhase c hE (masslessLittleGroupEquiv c hE x) = x.right := by
  simp

end Vector

end Lorentz
