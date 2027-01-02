/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.LinearPolarization
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexLittleGroupRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.HermitianMinkowskiForm
/-!

# The circular polarizations of a photon

## i. Overview

A photon of energy `E` moving along the z axis has the four-momentum `masslessMomentum c E 2`,
where `c` is the speed of light. Its two linear polarizations,
`Lorentz.Vector.linearPolarization c E 0` and `Lorentz.Vector.linearPolarization c E 1`, are the
classes of the unit vectors `e_x` and `e_y`. A rotation about the direction of motion turns them
into each other, so neither of them is a state of definite helicity.

In this module we define the circular polarizations `Lorentz.Vector.circularPolarization c E s`.
For a sign `s = ± 1` it is the complex polarization `e_x + i s e_y`, an element of
`ℂ ⊗[ℝ] PolarizationSpace (masslessMomentum c E 2)`. The little group acts on it through
`Lorentz.Vector.PolarizationSpace.complexLittleGroupRep`.
- The null rotations act trivially, and the axial rotation of the phase `w` multiplies the
  circular polarization by `w ^ (-2 s)`. So every little-group element `A` multiplies it by the
  power `-2 s` of its helicity phase.
- In other words, the line through the circular polarization carries the helicity representation
  `Lorentz.Vector.helicityRepresentation c hE (-2 s)`, where `hE` says the energy is nonzero.
- The rotation by the angle `θ` about the direction of motion multiplies `e_x + i s e_y` by
  `exp(-i s θ)`.

The two circular polarizations are linearly independent and span the complex polarizations. So
the photon has exactly two helicity states, of helicities `± 1`, and no state of helicity zero.
Which of them is called positive depends on the sign convention for the phase of a rotation.

Two matrices of `SL(2, ℂ)` can take the momentum of this photon to the same momentum. They differ
by a little-group element. The transported circular polarizations then differ by the phase through
which this element acts. So the line of polarizations of one helicity at a momentum is well
defined, although its generator is not.

The two circular polarizations are orthogonal in the Hermitian Minkowski product of complex
polarizations, `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm`. Each has Hermitian
Minkowski square `-2`. So, divided by `√2`, they are orthonormal for minus this product, the inner
product of the photon's polarization states.

## ii. Key results

- `Lorentz.Vector.circularPolarization` : the circular polarizations `e_x ± i e_y` of a photon
  moving along the z axis.
- `Lorentz.Vector.complexLittleGroupRep_circularPolarization` : a little-group element multiplies
  a circular polarization by a power of its helicity phase.
- `Lorentz.Vector.complexLittleGroupRep_smul_circularPolarization` : the line through the
  circular polarization with sign `s` carries the helicity representation for `-2 s`.
- `Lorentz.Vector.complexLittleGroupRep_axialRotation_circleExp_circularPolarization` : the
  rotation by the angle `θ` about the direction of motion multiplies `e_x + i s e_y` by
  `exp(-i s θ)`.
- `Lorentz.Vector.linearIndependent_circularPolarization` and
  `Lorentz.Vector.span_range_circularPolarization` : for nonzero energy, the two circular
  polarizations form a basis of the complex polarizations.
- `Lorentz.Vector.baseChange_transport_circularPolarization` : two `SL(2, ℂ)` matrices that take
  the momentum of a photon moving along the z axis to the same momentum carry its circular
  polarization to polarizations differing by a helicity phase.
- `Lorentz.Vector.span_baseChange_transport_circularPolarization_eq` : the line of polarizations
  of one helicity at the new momentum does not depend on the matrix.
- `Lorentz.Vector.hermitianMinkowskiForm_circularPolarization_self` : each circular polarization
  has Hermitian Minkowski square `-2`.
- `Lorentz.Vector.hermitianMinkowskiForm_circularPolarization_neg` : the circular polarizations of
  opposite helicities are orthogonal.

## iii. Table of contents

- A. The circular polarizations
- B. The circular polarizations have definite helicity
- C. The circular polarizations form a basis
- D. Transport by two matrices with the same final momentum
- E. The circular polarizations are orthogonal

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the polarizations of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PolarizationSpace TensorProduct Complex

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The circular polarizations

-/

/-- The circular polarization with sign `s = ± 1` of a photon of energy `E` moving along the
z axis, with `c` the speed of light. It is the complex polarization `e_x + i s e_y`: the linear
polarization along the x axis plus `i s` times the linear polarization along the y axis. -/
noncomputable def circularPolarization (c : SpeedOfLight) (E : ℝ) (s : ℤˣ) :
    ℂ ⊗[ℝ] PolarizationSpace (masslessMomentum c E (2 : Fin 3)) :=
  (1 : ℂ) ⊗ₜ linearPolarization c E 0 + ((s : ℤ) * I : ℂ) ⊗ₜ linearPolarization c E 1

/-- The circular polarization with sign `s` is the linear polarization along the x axis plus
`i s` times the linear polarization along the y axis. -/
lemma circularPolarization_eq (c : SpeedOfLight) (E : ℝ) (s : ℤˣ) :
    circularPolarization c E s =
      (1 : ℂ) ⊗ₜ linearPolarization c E 0 + ((s : ℤ) * I : ℂ) ⊗ₜ linearPolarization c E 1 :=
  rfl

/-!

## B. The circular polarizations have definite helicity

-/

/-- The axial rotation of the phase `w` multiplies the circular polarization with sign `s` by
`w ^ (-2 s)`. It turns the two linear polarizations into each other by the angle of `w ^ 2`, and
the combination `e_x + i s e_y` only picks up a phase. -/
lemma complexLittleGroupRep_axialRotation_circularPolarization (hE : E ≠ 0) (s : ℤˣ)
    (w : Circle) :
    complexLittleGroupRep (masslessMomentum c E (2 : Fin 3)) (axialRotation c hE w)
        (circularPolarization c E s) =
      ((w : ℂ) ^ (-2 * (s : ℤ))) • circularPolarization c E s := by
  rw [circularPolarization_eq, map_add, complexLittleGroupRep_tmul, complexLittleGroupRep_tmul,
    littleGroupRep_axialRotation_linearPolarization_zero,
    littleGroupRep_axialRotation_linearPolarization_one]
  simp only [tmul_add, tmul_smul, smul_tmul']
  rw [add_add_add_comm, ← add_tmul, ← add_tmul, _root_.smul_add, smul_tmul', smul_tmul']
  have hw : ((w : ℂ) ^ 2)⁻¹ = starRingEnd ℂ ((w : ℂ) ^ 2) := by
    rw [← Circle.coe_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  obtain rfl | rfl := Int.units_eq_one_or s
  · have h : (w : ℂ) ^ (-2 * ((1 : ℤˣ) : ℤ)) = starRingEnd ℂ ((w : ℂ) ^ 2) := by
      rw [← hw, Units.val_one, mul_one, zpow_neg, zpow_ofNat]
    rw [h]
    generalize (w : ℂ) ^ 2 = z
    congr 2 <;> apply Complex.ext <;> simp
  · have h : (w : ℂ) ^ (-2 * ((-1 : ℤˣ) : ℤ)) = (w : ℂ) ^ 2 := by
      rw [Units.val_neg, Units.val_one]
      norm_num
    rw [h]
    generalize (w : ℂ) ^ 2 = z
    congr 2 <;> apply Complex.ext <;> simp

/-- The rotation by the angle `θ` about the direction of motion, lifted to the axial rotation of
the phase `exp(i θ / 2)`, multiplies the circular polarization with sign `s = ± 1`,
`e_x + i s e_y`, by `exp(-i s θ)`. -/
lemma complexLittleGroupRep_axialRotation_circleExp_circularPolarization (hE : E ≠ 0) (s : ℤˣ)
    (θ : ℝ) :
    complexLittleGroupRep (masslessMomentum c E (2 : Fin 3))
        (axialRotation c hE (Circle.exp (θ / 2))) (circularPolarization c E s) =
      Complex.exp ((-(s : ℤ) * θ : ℝ) * I) • circularPolarization c E s := by
  rw [complexLittleGroupRep_axialRotation_circularPolarization, ← Circle.coe_zpow,
    ← Circle.exp_intCast_mul, Circle.coe_exp]
  congr 3
  push_cast
  ring

/-- Every element `A` of the little group multiplies the circular polarization with sign `s` by
the power `-2 s` of its helicity phase. The null rotations act trivially on the polarizations, so
only the axial-rotation part of `A` matters. -/
lemma complexLittleGroupRep_circularPolarization (hE : E ≠ 0) (s : ℤˣ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    complexLittleGroupRep (masslessMomentum c E (2 : Fin 3)) A (circularPolarization c E s) =
      ((helicityPhase c hE A : ℂ) ^ (-2 * (s : ℤ))) • circularPolarization c E s := by
  rw [complexLittleGroupRep_eq_of_littleGroupRep_eq
    (littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase hE A),
    complexLittleGroupRep_axialRotation_circularPolarization]

/-- The line through the circular polarization with sign `s` carries the helicity representation
for `-2 s`. A little-group element `A` acts on the complex number `v` times the circular
polarization as the helicity representation for `-2 s` acts on `v`. So multiplying complex numbers
by the circular polarization intertwines the two representations. -/
lemma complexLittleGroupRep_smul_circularPolarization (hE : E ≠ 0) (s : ℤˣ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    complexLittleGroupRep (masslessMomentum c E (2 : Fin 3)) A (v • circularPolarization c E s) =
      helicityRepresentation c hE (-2 * (s : ℤ)) A v • circularPolarization c E s := by
  rw [map_smul, complexLittleGroupRep_circularPolarization, smul_smul,
    helicityRepresentation_apply, mul_comm]

/-!

## C. The circular polarizations form a basis

-/

/-- For nonzero energy, the two circular polarizations `e_x + i e_y` and `e_x - i e_y` are
linearly independent over the complex numbers. -/
lemma linearIndependent_circularPolarization (hE : E ≠ 0) :
    LinearIndependent ℂ ![circularPolarization c E 1, circularPolarization c E (-1)] := by
  let B := Algebra.TensorProduct.basis ℂ (Module.Basis.mk (linearIndependent_linearPolarization c E)
    (span_range_linearPolarization (c := c) hE).ge)
  have hB (s : ℤˣ) : circularPolarization c E s = B 0 + ((s : ℤ) * I : ℂ) • B 1 := by
    simp [B, circularPolarization_eq, Algebra.TensorProduct.basis_apply, smul_tmul']
  rw [LinearIndependent.pair_iff]
  intro a b h
  rw [hB, hB] at h
  have h0 := congrArg (fun x => B.repr x 0) h
  have h1 := congrArg (fun x => B.repr x 1) h
  simp at h0 h1
  have hab : a - b = 0 :=
    (mul_eq_zero.mp (by linear_combination h1 : (a - b) * I = 0)).resolve_right I_ne_zero
  exact ⟨by linear_combination (h0 + hab) / 2, by linear_combination (h0 - hab) / 2⟩

/-- For nonzero energy, the two circular polarizations span the complex polarizations. Every
polarization state of the photon is a superposition of the two helicity states. -/
lemma span_range_circularPolarization (hE : E ≠ 0) :
    Submodule.span ℂ (Set.range ![circularPolarization c E 1, circularPolarization c E (-1)]) =
      ⊤ :=
  (linearIndependent_circularPolarization hE).span_eq_top_of_card_eq_finrank (by
    rw [Module.finrank_baseChange, finrank_of_minkowskiProduct_self_eq_zero
      (masslessMomentum_ne_zero hE 2) (minkowskiProduct_masslessMomentum_self 2),
      Fintype.card_fin])

/-!

## D. Transport by two matrices with the same final momentum

-/

/-- Two `SL(2, ℂ)` matrices that take the momentum of a photon moving along the z axis to the same
momentum carry its circular polarization with sign `s` to polarizations differing by a power of a
helicity phase. -/
lemma baseChange_transport_circularPolarization (hE : E ≠ 0) {A₁ A₂ : SL(2, ℂ)} {p : Vector 3}
    (B : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup)
    (hB : A₂ = A₁ * B) (h : toLorentzGroup A₁ • masslessMomentum c E (2 : Fin 3) = p)
    (h' : toLorentzGroup A₂ • masslessMomentum c E (2 : Fin 3) = p) (s : ℤˣ) :
    (transport h').baseChange ℂ (circularPolarization c E s) =
      ((helicityPhase c hE B : ℂ) ^ (-2 * (s : ℤ))) •
        (transport h).baseChange ℂ (circularPolarization c E s) := by
  rw [baseChange_transport_eq_comp_complexLittleGroupRep B hB h h', LinearMap.comp_apply,
    complexLittleGroupRep_circularPolarization hE, map_smul]

/-- The line of circular polarizations of one helicity of a photon does not depend on which
`SL(2, ℂ)` matrix carries it to its momentum from the momentum of a photon moving along the z
axis. -/
lemma span_baseChange_transport_circularPolarization_eq (hE : E ≠ 0) {A₁ A₂ : SL(2, ℂ)}
    {p : Vector 3} (h : toLorentzGroup A₁ • masslessMomentum c E (2 : Fin 3) = p)
    (h' : toLorentzGroup A₂ • masslessMomentum c E (2 : Fin 3) = p) (s : ℤˣ) :
    ℂ ∙ (transport h').baseChange ℂ (circularPolarization c E s) =
      ℂ ∙ (transport h).baseChange ℂ (circularPolarization c E s) := by
  obtain ⟨B, hB⟩ := exists_eq_mul_of_toLorentzGroup_smul_eq h h'
  rw [baseChange_transport_circularPolarization hE B hB h h' s]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (zpow_ne_zero _ (Circle.coe_ne_zero _))) _

/-!

## E. The circular polarizations are orthogonal

-/

/-- The Hermitian Minkowski product of two circular polarizations of a photon moving along the
z axis is `-2` when their helicities agree and zero when they are opposite. -/
lemma hermitianMinkowskiForm_circularPolarization (s s' : ℤˣ) :
    hermitianMinkowskiForm _ (circularPolarization c E s) (circularPolarization c E s') =
      -1 - ((s : ℤ) * (s' : ℤ) : ℂ) := by
  simp only [circularPolarization_eq, map_add, LinearMap.add_apply, hermitianMinkowskiForm_tmul,
    minkowskiForm_linearPolarization]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, star_one, star_mul', star_intCast,
    Complex.star_def, conj_I]
  push_cast
  linear_combination (((s : ℤ) : ℂ) * ((s' : ℤ) : ℂ)) * I_sq

/-- The circular polarization of a photon moving along the z axis has Hermitian Minkowski square
`-2`. -/
@[simp]
lemma hermitianMinkowskiForm_circularPolarization_self (s : ℤˣ) :
    hermitianMinkowskiForm _ (circularPolarization c E s) (circularPolarization c E s) = -2 := by
  rw [hermitianMinkowskiForm_circularPolarization, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one]
  norm_num

/-- The two circular polarizations of a photon moving along the z axis, of opposite helicities,
are orthogonal in the Hermitian Minkowski product. -/
@[simp]
lemma hermitianMinkowskiForm_circularPolarization_neg (s : ℤˣ) :
    hermitianMinkowskiForm _ (circularPolarization c E s) (circularPolarization c E (-s)) = 0 := by
  rw [hermitianMinkowskiForm_circularPolarization, Units.val_neg, Int.cast_neg, mul_neg,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  norm_num

end Vector

end Lorentz
