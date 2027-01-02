/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.LinearPolarization
/-!

# Real polarization amplitudes of a photon

## i. Overview

Consider a photon travelling along the z axis. The real polarization vectors satisfy the
Lorenz condition and are taken modulo multiples of the four-momentum. The x and y components
are unchanged by this gauge freedom. They give the coordinates in the basis
`Lorentz.Vector.linearBasis` of linear polarizations.

The lifted little group acts on these coordinates by plane rotations. The rotation angle
is twice the argument of the helicity phase. In particular the sum of squares of the two
amplitudes is independent of the little-group transformation. It is minus the Minkowski product
of the polarization with itself, `Lorentz.Vector.PolarizationSpace.minkowskiForm`. So minus the
Minkowski product of two photon polarizations is the Euclidean dot product of their amplitudes.

## ii. Key results

- `Lorentz.Vector.linearBasis_repr_mk` : the transverse components are the amplitudes.
- `Lorentz.Vector.toMatrix_littleGroupRep_linearBasis` : the real rotation matrix.
- `Lorentz.Vector.linearBasis_equivFun_littleGroupRep_axialRotation_circleExp` : amplitudes after
  a rotation through a given angle.
- `Lorentz.Vector.sum_squares_linearBasis_equivFun_littleGroupRep` : conservation of squared length.
- `Lorentz.Vector.minkowskiForm_eq_neg_sum_linearBasis_equivFun_mul` : minus the Minkowski
  product of two polarizations is the dot product of their amplitudes.

## iii. Table of contents

- A. Transverse coordinates
- B. Rotations of the polarization plane
- C. The Minkowski product in the amplitudes

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace
open Real

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. Transverse coordinates

-/

/-- The x and y linear polarizations as a real basis for a photon moving along z.
The energy `E` is nonzero and `c` is the speed of light. -/
noncomputable def linearBasis (c : SpeedOfLight) (hE : E ≠ 0) :
    Module.Basis (Fin 2) ℝ (PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :=
  Module.Basis.mk (linearIndependent_linearPolarization c E) (span_range_linearPolarization hE).ge

variable (hE : E ≠ 0)

@[simp]
lemma linearBasis_apply (i : Fin 2) : linearBasis c hE i = linearPolarization c E i := by
  simp [linearBasis]

/-- Each real photon polarization is the sum of its two linearly polarized components. -/
lemma linearBasis_repr_zero_smul_add_repr_one_smul
    (v : PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    (linearBasis c hE).repr v 0 • linearPolarization c E 0 +
      (linearBasis c hE).repr v 1 • linearPolarization c E 1 = v := by
  simpa only [Fin.sum_univ_two, linearBasis_apply] using (linearBasis c hE).sum_repr v

/-- The linear polarization amplitudes of a photon are the transverse components of any
four-vector representing its polarization. -/
lemma linearBasis_repr_mk {ε : Vector 3} (hε : ⟪masslessMomentum c E 2, ε⟫ₘ = 0) (i : Fin 2) :
    (linearBasis c hE).repr (PolarizationSpace.mk _ ε hε) i = ε (Sum.inr i.castSucc) := by
  have h := linearBasis_repr_zero_smul_add_repr_one_smul hE (PolarizationSpace.mk _ ε hε)
  rw [linearPolarization_eq_mk, linearPolarization_eq_mk, ← mk_smul _ _ (by simp),
    ← mk_smul _ _ (by simp), ← mk_add _ _ (by simp), mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  have hi := congrArg (fun v : Vector 3 => v (Sum.inr i.castSucc)) ha
  fin_cases i <;> simpa [basis_apply] using hi

/-!

## B. Rotations of the polarization plane

-/

variable (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
  toRestrictedLorentzGroup)

/-- Each element of the little group fixing a photon’s momentum rotates its real polarization
plane by twice the argument of the element’s helicity phase. -/
lemma toMatrix_littleGroupRep_linearBasis :
    LinearMap.toMatrix (linearBasis c hE) (linearBasis c hE)
      (littleGroupRep (masslessMomentum c E (2 : Fin 3)) A) =
      !![((helicityPhase c hE A : ℂ) ^ 2).re, -((helicityPhase c hE A : ℂ) ^ 2).im;
        ((helicityPhase c hE A : ℂ) ^ 2).im, ((helicityPhase c hE A : ℂ) ^ 2).re] := by
  rw [littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase hE A]
  ext i j
  rw [LinearMap.toMatrix_apply, linearBasis_apply]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [littleGroupRep_axialRotation_linearPolarization_zero]
    simp only [map_add, map_smul, ← linearBasis_apply hE, Module.Basis.repr_self]
    fin_cases i <;> simp
  · rw [littleGroupRep_axialRotation_linearPolarization_one]
    simp only [map_add, map_smul, ← linearBasis_apply hE, Module.Basis.repr_self]
    fin_cases i <;> simp

/-- The little group fixing a photon’s momentum mixes its two real linear polarization
amplitudes by the real and imaginary parts of the squared helicity phase. -/
lemma linearBasis_equivFun_littleGroupRep
    (v : PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    (linearBasis c hE).equivFun (littleGroupRep _ A v) =
      Matrix.mulVec !![((helicityPhase c hE A : ℂ) ^ 2).re, -((helicityPhase c hE A : ℂ) ^ 2).im;
        ((helicityPhase c hE A : ℂ) ^ 2).im, ((helicityPhase c hE A : ℂ) ^ 2).re]
        ((linearBasis c hE).equivFun v) := by
  rw [← toMatrix_littleGroupRep_linearBasis hE A]
  exact (LinearMap.toMatrix_mulVec_repr (linearBasis c hE) (linearBasis c hE) _ v).symm

/-- A rotation about a photon’s direction of travel mixes its two linear polarization
amplitudes by the cosine and sine of the rotation angle. -/
lemma linearBasis_equivFun_littleGroupRep_axialRotation_circleExp (θ : ℝ)
    (v : PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    (linearBasis c hE).equivFun (littleGroupRep _ (axialRotation c hE (Circle.exp (θ / 2))) v) =
      Matrix.mulVec !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
        ((linearBasis c hE).equivFun v) := by
  have hw : ((Circle.exp (θ / 2) : ℂ)) ^ 2 = Complex.exp (θ * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [linearBasis_equivFun_littleGroupRep, helicityPhase_axialRotation, hw,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The little group fixing a photon’s momentum preserves the sum of squares of its two
real linear polarization amplitudes. -/
lemma sum_squares_linearBasis_equivFun_littleGroupRep
    (v : PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    ∑ i, ((linearBasis c hE).equivFun (littleGroupRep _ A v) i) ^ 2 =
      ∑ i, ((linearBasis c hE).equivFun v i) ^ 2 := by
  simp only [linearBasis_equivFun_littleGroupRep]
  have hw : ‖(helicityPhase c hE A : ℂ) ^ 2‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
  generalize (helicityPhase c hE A : ℂ) ^ 2 = z at hw ⊢
  generalize (linearBasis c hE).equivFun v = x
  have hz := Complex.sq_norm z
  rw [hw, Complex.normSq_apply] at hz
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  linear_combination -(x 0 ^ 2 + x 1 ^ 2) * hz

/-- For a photon travelling along z, a positive quarter turn about the z axis exchanges the
linear polarization amplitudes and reverses the sign of the new x amplitude. -/
lemma linearBasis_equivFun_littleGroupRep_axialRotation_pi_div_four
    (v : PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    (linearBasis c hE).equivFun (littleGroupRep _ (axialRotation c hE (Circle.exp (π / 4))) v) =
      ![-(linearBasis c hE).equivFun v 1, (linearBasis c hE).equivFun v 0] := by
  rw [show π / 4 = π / 2 / 2 by ring, linearBasis_equivFun_littleGroupRep_axialRotation_circleExp]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-!

## C. The Minkowski product in the amplitudes

-/

/-- Minus the Minkowski product of two real polarizations of a photon travelling along z is the
sum of the products of their linear polarization amplitudes. -/
lemma minkowskiForm_eq_neg_sum_linearBasis_equivFun_mul
    (x y : PolarizationSpace (masslessMomentum c E (2 : Fin 3))) :
    minkowskiForm _ x y =
      -∑ i, (linearBasis c hE).equivFun x i * (linearBasis c hE).equivFun y i := by
  obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
  obtain ⟨η, hη, rfl⟩ := exists_mk_eq y
  have h1 := (minkowskiProduct_masslessMomentum_eq_zero_iff hE 2 ε).mp hε
  have h2 := (minkowskiProduct_masslessMomentum_eq_zero_iff hE 2 η).mp hη
  simp only [Module.Basis.equivFun_apply, linearBasis_repr_mk, minkowskiForm_mk,
    minkowskiProduct_toCoord, Fin.sum_univ_two, Fin.sum_univ_three, h1, h2]
  simp

end Vector

end Lorentz
