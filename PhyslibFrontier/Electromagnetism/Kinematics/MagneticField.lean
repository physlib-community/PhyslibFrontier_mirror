/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
/-!

# Smoothness and superposition of the magnetic field

## i. Overview

The magnetic field `B = ∇ × A` is built from first derivatives of the electromagnetic potential.
So at a fixed time it has one order of smoothness in space less than the potential. Physlib gives
this for the components of the magnetic field matrix. Here we state it for the vector field `B`
itself, as needed to apply vector calculus identities such as `∇ × (∇ × B)` to it. We also show
that at a fixed point the magnetic field is differentiable in time, as needed to take `∂B/∂t`.

The magnetic field depends linearly on the potential. So the magnetic field matrix of a sum of
potentials is the sum of their magnetic field matrices. This is used, for example, to add the
magnetic field of a wave and that of its image in a mirror.

The magnetic field matrix is also antisymmetric. This relates the two ways of pairing it with the
spatial derivatives of the electric field.

## ii. Key results

- `Electromagnetism.ElectromagneticPotential.magneticField_space_contDiff` : at a fixed time, the
  magnetic field is one order less smooth in space than the potential.
- `Electromagnetism.ElectromagneticPotential.magneticField_differentiable_time` : at a fixed point,
  the magnetic field of a twice differentiable potential is differentiable in time.
- `Electromagnetism.ElectromagneticPotential.contDiff_of_magneticField_eq_comp_eval` : a magnetic
  field that depends only on `x₀` has a profile as smooth as the field.
- `Electromagnetism.ElectromagneticPotential.magneticFieldMatrix_add` : the magnetic field matrix
  of a sum of potentials.

## iii. Table of contents

- A. Smoothness of the magnetic field
- B. The magnetic field matrix of a sum of potentials
- C. The magnetic field matrix and the derivatives of the electric field

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.2 (the magnetic field as the
  curl of the vector potential). [ref: jackson1999classical]
* Wikipedia contributors, Electromagnetic four-potential, section Definition, the magnetic field
  `B = ∇ × A` in terms of the vector potential.
  <https://en.wikipedia.org/wiki/Electromagnetic_four-potential#Definition>.
  [ref: wikipedia_electromagnetic_four_potential]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 5.15, pp. 208–212 (Faraday's law
  of induction). Its differential form, which contains `∂B/∂t`, is eq. (5.143) on p. 211.
  [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the decay of
  the magnetic field with depth into a superconductor). [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., Introduction, section I.3 (linear
  superposition). [ref: jackson1999classical]
* Wikipedia contributors, Electromagnetic tensor, section Definition, subsection Relationship
  with the classical fields, the magnetic field as the space-space components of the field
  strength.
  <https://en.wikipedia.org/wiki/Electromagnetic_tensor#Relationship_with_the_classical_fields>.
  [ref: wikipedia_electromagnetic_tensor]

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

/-!

## A. Smoothness of the magnetic field

-/

/-- At a fixed time, the magnetic field of an `(n + 1)`-times differentiable electromagnetic
potential is `n`-times differentiable in space. -/
lemma magneticField_space_contDiff {n : WithTop ℕ∞} {c : SpeedOfLight}
    (A : ElectromagneticPotential) (hA : ContDiff ℝ (n + 1) A) (t : Time) :
    ContDiff ℝ n (A.magneticField c t) := by
  rw [magneticField_eq_magneticFieldMatrix A (hA.differentiable (by simp))]
  refine contDiff_euclidean.mpr fun i => ?_
  exact (magneticFieldMatrix_space_contDiff A hA t _).neg

/-- At a fixed point of space, the magnetic field of a twice differentiable electromagnetic
potential is differentiable in time. This is needed to take its time derivative, for example in
Faraday's law (Jackson, section 5.15). -/
lemma magneticField_differentiable_time {c : SpeedOfLight} (A : ElectromagneticPotential)
    (hA : ContDiff ℝ 2 A) (x : Space) :
    Differentiable ℝ (fun t => A.magneticField c t x) := by
  rw [magneticField_eq]
  exact Space.curl_differentiable_time _ (vectorPotential_contDiff A hA) x

/-- If at a fixed time the magnetic field depends only on the coordinate `x₀`, as
`B(x) = b(x₀)`, then the profile `b` is as smooth in `x₀` as the field is in space. This is the
case for a field that varies only with the depth below a flat surface. -/
lemma contDiff_of_magneticField_eq_comp_eval {n : WithTop ℕ∞} {c : SpeedOfLight}
    (A : ElectromagneticPotential) (hA : ContDiff ℝ (n + 1) A) (t : Time)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, A.magneticField c t x = b (x 0)) :
    ContDiff ℝ n b := by
  have hbB : b = fun s => A.magneticField c t (s • Space.basis 0) :=
    funext fun s => by rw [hb]; simp
  rw [hbB]
  exact (A.magneticField_space_contDiff hA t).comp (contDiff_id.smul contDiff_const)

/-!

## B. The magnetic field matrix of a sum of potentials

-/

/-- The magnetic field matrix of the sum of two potentials is the sum of their magnetic field
matrices. This is the superposition principle for the magnetic field (Jackson, section I.3), in
any number of space dimensions. -/
lemma magneticFieldMatrix_add {d : ℕ} {c : SpeedOfLight} {A B : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) :
    (A + B).magneticFieldMatrix c = A.magneticFieldMatrix c + B.magneticFieldMatrix c := by
  funext t x ij
  simp only [magneticFieldMatrix_eq, Pi.add_apply]
  exact toFieldStrength_eval_add _ _ _ hA hB _ _

@[simp]
lemma magneticFieldMatrix_zero_potential {d : ℕ} (c : SpeedOfLight) :
    (0 : ElectromagneticPotential d).magneticFieldMatrix c = 0 := by
  have h : Differentiable ℝ (0 : ElectromagneticPotential d) := differentiable_const _
  have he := magneticFieldMatrix_add (c := c) h h
  rw [zero_add] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

/-!

## C. The magnetic field matrix and the derivatives of the electric field

-/

open Space in
lemma sum_magneticFieldMatrix_mul_deriv_electricField_swap {d : ℕ} (c : SpeedOfLight)
    (A : ElectromagneticPotential d) (t : Time) (x : Space d) :
    ∑ i, ∑ j, A.magneticFieldMatrix c t x (i, j) * ∂[j] (A.electricField c t · i) x =
      -∑ i, ∑ j, A.magneticFieldMatrix c t x (i, j) * ∂[i] (A.electricField c t · j) x := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [A.magneticFieldMatrix_antisymm t x j i]
  ring

end ElectromagneticPotential

end Electromagnetism
