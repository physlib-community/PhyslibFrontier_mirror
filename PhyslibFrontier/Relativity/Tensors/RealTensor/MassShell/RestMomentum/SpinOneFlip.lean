/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinFlip
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneEquiv
/-!

# The spin flip of polarization vectors of a massive particle of spin one at rest

## i. Overview

Time reversal reverses every angular momentum, and in quantum mechanics it acts by an antiunitary
operator. A massive vector boson at rest has a complex polarization vector `w` in `ℂ³` as spin
state. On it acts the spin-one representation `Lorentz.Vector.spinOneRepresentation` of the lifted
little group, by the rotation of each little-group element. The polarization vector is the
spatial part of the Proca four-vector potential. The spatial part of a vector potential changes
sign under time reversal, as a velocity or a current does. So time reversal sends the polarization
vector `w` to minus its complex conjugate. This is the spin flip of polarization vectors,
`Lorentz.Vector.spinOneFlip`.

The spin flip commutes with every rotation, since rotations have real matrices. It reverses the
spin component along every axis, since the spin-one matrices `lorentzAlgebra.spinOneMatrix i` are
the imaginary unit times real matrices. Applied twice it gives back every polarization vector, as
it must for integer spin. It sends the circular polarization `![1, I, 0]`, of spin component `1`
along the z axis, to minus the circular polarization `![1, -I, 0]`, of spin component `-1`. Here
`I` is the imaginary unit.

The same particle has the spin states of spin `1` as spin states, with the spin flip
`Lorentz.Vector.spinFlip 2`. The change from polarization vectors to spin states,
`Lorentz.Vector.spinOneEquiv`, turns one spin flip into the other, signs included.

## ii. Key results

- `Lorentz.Vector.spinOneFlip` : the spin flip of polarization vectors, an antiunitary operator.
- `Lorentz.Vector.inner_spinOneFlip_spinOneFlip` : it keeps the overlap of two polarization vectors
  up to complex conjugation.
- `Lorentz.Vector.spinOneFlip_spinOneFlip` : applied twice it gives back every polarization vector.
- `Lorentz.Vector.spinOneRepresentation_spinOneFlip` : it commutes with the rotations of the little
  group.
- `Lorentz.Vector.spinOneFlip_toEuclideanCLM_spinOneMatrix_apply` : it reverses every spin
  component.
- `Lorentz.Vector.spinOneFlip_toLp_one_I_zero` : it reverses the spin component of a circular
  polarization.
- `Lorentz.Vector.spinOneEquiv_spinOneFlip` : on spin states it is the spin flip of spin `1`.

## iii. Table of contents

- A. The spin flip
- B. Rotations and spin
- C. Spin states

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of time reversal on
  one-particle states, which flips the spin. [ref: weinberg1995_qft1]
* Wikipedia, T-symmetry, section Anti-unitary representation of time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Anti-unitary_representation_of_time_reversal>.
  [ref: wikipedia_t_symmetry]
* Wikipedia, Spherical basis, section "Basis definition", the spherical components of a vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup Complex

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The spin flip

-/

/-- The spin flip of the polarization vectors of a particle of spin one, the action of time
reversal on them. It sends the polarization vector `w` to minus its complex conjugate. It is
antiunitary. -/
def spinOneFlip : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun w := WithLp.toLp 2 fun i => -star (w.ofLp i)
  invFun w := WithLp.toLp 2 fun i => -star (w.ofLp i)
  map_add' v w := by
    ext i
    simp only [PiLp.add_apply, star_add, neg_add]
  map_smul' a w := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
    simp
  left_inv w := by
    ext i
    simp
  right_inv w := by
    ext i
    simp
  norm_map' w := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp

lemma ofLp_spinOneFlip_apply (w : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (spinOneFlip w).ofLp i = -star (w.ofLp i) := rfl

/-- The spin flip keeps the overlap of two polarization vectors up to complex conjugation. -/
lemma inner_spinOneFlip_spinOneFlip (v w : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (spinOneFlip v) (spinOneFlip w) = inner ℂ w v := by
  simp only [PiLp.inner_apply, ofLp_spinOneFlip_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, map_neg, Complex.conj_conj, neg_mul_neg]
  ring

/-- Applying the spin flip twice gives back every polarization vector. -/
lemma spinOneFlip_spinOneFlip (w : EuclideanSpace ℂ (Fin 3)) :
    spinOneFlip (spinOneFlip w) = w := by
  ext i
  simp [ofLp_spinOneFlip_apply]

/-!

## B. Rotations and spin

-/

/-- For a particle of nonzero mass at rest, the spin flip of polarization vectors commutes with
every rotation of the little group. -/
lemma spinOneRepresentation_spinOneFlip (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (w : EuclideanSpace ℂ (Fin 3)) :
    spinOneRepresentation c hm A (spinOneFlip w) =
      spinOneFlip (spinOneRepresentation c hm A w) := by
  ext i
  simp only [ofLp_spinOneRepresentation_apply, ofLp_spinOneFlip_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, mul_neg,
    Finset.sum_neg_distrib]

/-- The spin flip of polarization vectors reverses the spin component along every coordinate
axis. -/
lemma spinOneFlip_toEuclideanCLM_spinOneMatrix_apply (i : Fin 3) (w : EuclideanSpace ℂ (Fin 3)) :
    spinOneFlip (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (lorentzAlgebra.spinOneMatrix i) w) =
      -Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (lorentzAlgebra.spinOneMatrix i)
        (spinOneFlip w) := by
  ext j
  rw [ofLp_spinOneFlip_apply, PiLp.neg_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> fin_cases j <;>
    simp [lorentzAlgebra.spinOneMatrix_zero, lorentzAlgebra.spinOneMatrix_one,
      lorentzAlgebra.spinOneMatrix_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ofLp_spinOneFlip_apply]

/-- The spin flip sends the circular polarization `![1, I, 0]`, with `I` the imaginary unit, to
minus the circular polarization `![1, -I, 0]` of opposite spin component along the z axis. -/
lemma spinOneFlip_toLp_one_I_zero :
    spinOneFlip (WithLp.toLp 2 ![1, I, 0]) = -WithLp.toLp 2 ![1, -I, 0] := by
  ext j
  fin_cases j <;> simp [ofLp_spinOneFlip_apply]

/-!

## C. Spin states

-/

/-- For a particle of nonzero mass, changing from polarization vectors to spin states turns the
spin flip of polarization vectors into the spin flip of spin `1`. -/
lemma spinOneEquiv_spinOneFlip (hm : m ≠ 0) (w : EuclideanSpace ℂ (Fin 3)) :
    spinOneEquiv c hm (spinOneFlip w) = spinFlip 2 (spinOneEquiv c hm w) := by
  ext l
  rw [ofLp_spinFlip_apply, spinOneEquiv_apply, spinOneEquiv_apply]
  fin_cases l <;> simp [ofLp_spinOneFlip_apply, Fin.rev] <;> ring

end Vector

end Lorentz
