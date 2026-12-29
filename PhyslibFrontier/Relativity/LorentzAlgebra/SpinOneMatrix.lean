/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Normed.Algebra.Exponential
public import PhyslibFrontier.Mathematics.Modules.SphericalBasisMatrix
public import PhyslibFrontier.Relativity.LorentzAlgebra.Basis
public import PhyslibFrontier.Relativity.LorentzAlgebra.HomogeneousPolynomialRepresentation.SpinMatrix
/-!

# The spin-one matrices in the Cartesian basis

## i. Overview

A massive particle of spin one at rest is described by a complex polarization vector, an element
of `ℂ³`. A spatial rotation turns this vector as it turns any spatial vector. The rotation
generator `J_i` about the coordinate axis `i`, Physlib's `lorentzAlgebra.rotation i`, acts on space
as the cross product with the unit vector along that axis. The spin matrix of spin one along the
axis `i`, in units of `ℏ`, is the imaginary unit `I` times this action. This is
`lorentzAlgebra.spinOneMatrix i`. Its entries are `-I ε_{ijk}`, with `ε` the Levi-Civita symbol.
So the entry in row `i + 1` and column `i + 2` is `-I`. The entry in row `i + 2` and column
`i + 1` is `I`. All other entries vanish.

These matrices are the spin matrices of spin one in the Cartesian basis of polarization vectors.
They are Hermitian, so each spin component is an observable. They obey the angular momentum
commutation relations. The square of the total spin is `2 = j (j + 1)` times the identity, for
`j = 1`. The polarization vector along the z axis has spin component `0` along this axis. The
circular polarization vectors `![1, s * I, 0]`, with the sign `s = ± 1`, have spin component `s`.
For a polarization vector `v` of unit length, `star v ⬝ᵥ (spinOneMatrix i *ᵥ v)` is the
expectation value of the spin along the axis `i`. It is the component `i` of `I (v ⨯₃ star v)`.
So a linear polarization, a vector with real components, has spin expectation value zero.

For a unit vector `u`, the spin along `u` is `∑ i, u i • spinOneMatrix i`. It is `I` times the
cross product matrix of `u`. So the exponential `exp (-(θ * I) • ∑ i, u i • spinOneMatrix i)` is
the exponential of `θ` times this cross product matrix. Its value is Rodrigues' rotation matrix
for the rotation by the angle `θ` about `u`. In this sense the spin matrices generate the
rotations of polarization vectors. Conversely, a rotation matrix `R` turns the spin along `u` into
the spin along the rotated axis `R *ᵥ u`, by conjugation with `R`. So the spin-one matrices
transform as the components of a vector.

The spin matrices of spin `1` in the basis of spin states, `lorentzAlgebra.spinMatrix 2`, are the
same matrices after the change to the spherical basis. This change of basis is the unitary matrix
`Matrix.sphericalBasisMatrix`. It sends a polarization vector to its components in the spherical
basis, the amplitudes of spin component `1`, `0` and `-1` along the z axis.

## ii. Key results

- `lorentzAlgebra.spinOneMatrix` : the spin-one matrix along a coordinate axis.
- `lorentzAlgebra.spinOneMatrix_apply` : its entries are `-I ε_{ijk}`.
- `lorentzAlgebra.spinOneMatrix_zero`, `lorentzAlgebra.spinOneMatrix_one` and
  `lorentzAlgebra.spinOneMatrix_two` : the three matrices written out.
- `lorentzAlgebra.isHermitian_spinOneMatrix` : the spin-one matrices are Hermitian.
- `lorentzAlgebra.spinOneMatrix_mul_spinOneMatrix_sub_spinOneMatrix_mul_spinOneMatrix` : the
  angular momentum commutation relations.
- `lorentzAlgebra.sum_spinOneMatrix_mul_self` : the square of the total spin is `2`.
- `lorentzAlgebra.spinOneMatrix_two_mulVec_single_two` and
  `lorentzAlgebra.spinOneMatrix_two_mulVec_one_I_zero` : the polarization vector along the z axis
  and the circular polarization vectors have definite spin along the z axis.
- `lorentzAlgebra.star_dotProduct_spinOneMatrix_mulVec` : the spin expectation value of a
  polarization vector `v` is `I (v ⨯₃ star v)`.
- `lorentzAlgebra.star_dotProduct_spinOneMatrix_mulVec_ofReal` : a linear polarization has spin
  expectation value zero.
- `lorentzAlgebra.sum_smul_spinOneMatrix` : the spin along a vector `u` is `I` times the cross
  product matrix of `u`.
- `lorentzAlgebra.exp_neg_mul_I_smul_sum_smul_spinOneMatrix` : the spin along a unit vector
  generates Rodrigues' rotation matrix about it.
- `lorentzAlgebra.map_mul_sum_smul_spinOneMatrix_mul_transpose` : a rotation matrix `R` turns the
  spin along `u` into the spin along `R *ᵥ u`.
- `lorentzAlgebra.map_mul_spinOneMatrix_mul_transpose` : under rotations the spin-one matrices
  transform as a vector.
- `Matrix.sphericalBasisMatrix_mul_spinOneMatrix` : the change to the spherical basis turns the
  spin-one matrices into the spin matrices of spin `1` on spin states.

## iii. Table of contents

- A. The spin-one matrices
- B. The commutation relations and the total spin
- C. Polarizations of definite spin along the z axis
- D. The spin expectation value of a polarization vector
- E. Rotations
- F. The spin matrices of spin states

## iv. References

* Wikipedia contributors, 3D rotation group, section Lie algebra (the generators `L_x`, `L_y` and
  `L_z` of rotations of spatial vectors as `3 × 3` matrices; the spin-one matrices here are `I`
  times them).
  <https://en.wikipedia.org/wiki/3D_rotation_group#Lie_algebra>.
  [ref: wikipedia_3d_rotation_group]
* Wikipedia contributors, Angular momentum operator, section Commutation relations (the
  commutation relations of the components) and section Angular momentum as the generator of
  rotations (the rotation `exp(-I φ J_n / ħ)`).
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Commutation_relations>,
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Angular_momentum_as_the_generator_of_rotations>.
  [ref: wikipedia_angular_momentum_operator]
* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the rotation
  matrix `1 + sin θ K + (1 - cos θ) K²` of the cross product matrix `K` of the axis).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia, Spherical basis, section "Basis definition", the spherical basis vectors and the
  spherical components of a vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]
* Wikipedia contributors, Spin (physics), section Higher spins (the spin matrices of spin one in
  the basis of spin states).
  <https://en.wikipedia.org/wiki/Spin_(physics)#Higher_spins>. [ref: wikipedia_spin_physics]
* Wikipedia contributors, Cross product, section Algebraic properties (a rotation matrix `R`
  commutes with the cross product, `(R a) × (R b) = R (a × b)`).
  <https://en.wikipedia.org/wiki/Cross_product#Algebraic_properties>.
  [ref: wikipedia_cross_product]

-/

@[expose] public section

open Matrix Complex

namespace lorentzAlgebra

/-!

## A. The spin-one matrices

-/

/-- The spin matrix of a particle of spin one along the coordinate axis `i`, in units of `ℏ` and in
the Cartesian basis of polarization vectors. It is the imaginary unit times the action of the
rotation generator about this axis on spatial vectors. -/
noncomputable def spinOneMatrix (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  I • Matrix.of fun j k => ((rotation i).1 (Sum.inr j) (Sum.inr k) : ℂ)

/-- The entries of the spin-one matrix along the axis `i` are `-I ε_{ijk}`, with `I` the imaginary
unit and `ε` the Levi-Civita symbol. -/
lemma spinOneMatrix_apply (i j k : Fin 3) :
    spinOneMatrix i j k =
      if j = i + 1 ∧ k = i + 2 then -I else if j = i + 2 ∧ k = i + 1 then I else 0 := by
  rw [spinOneMatrix, Matrix.smul_apply, of_apply, rotation_val_apply]
  simp only [Sum.inr.injEq]
  split_ifs <;> simp

/-- The spin-one matrix along the x axis, with `I` the imaginary unit. -/
lemma spinOneMatrix_zero : spinOneMatrix 0 = !![0, 0, 0; 0, 0, -I; 0, I, 0] := by
  ext j k
  rw [spinOneMatrix_apply]
  fin_cases j <;> fin_cases k <;> simp

/-- The spin-one matrix along the y axis, with `I` the imaginary unit. -/
lemma spinOneMatrix_one : spinOneMatrix 1 = !![0, 0, I; 0, 0, 0; -I, 0, 0] := by
  ext j k
  rw [spinOneMatrix_apply]
  fin_cases j <;> fin_cases k <;> simp

/-- The spin-one matrix along the z axis, with `I` the imaginary unit. -/
lemma spinOneMatrix_two : spinOneMatrix 2 = !![0, -I, 0; I, 0, 0; 0, 0, 0] := by
  ext j k
  rw [spinOneMatrix_apply]
  fin_cases j <;> fin_cases k <;> simp

/-- The spin-one matrices are Hermitian, so the spin component along each coordinate axis is an
observable. -/
lemma isHermitian_spinOneMatrix (i : Fin 3) : (spinOneMatrix i).IsHermitian := by
  ext j k
  rw [conjTranspose_apply, spinOneMatrix_apply, spinOneMatrix_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-!

## B. The commutation relations and the total spin

-/

/-- The spin-one matrices obey the angular momentum commutation relations. The commutator of the
spin-one matrices along the axes `i` and `i + 1` is the imaginary unit `I` times the spin-one
matrix along the axis `i + 2`. -/
lemma spinOneMatrix_mul_spinOneMatrix_sub_spinOneMatrix_mul_spinOneMatrix (i : Fin 3) :
    spinOneMatrix i * spinOneMatrix (i + 1) - spinOneMatrix (i + 1) * spinOneMatrix i =
      I • spinOneMatrix (i + 2) := by
  match i with
  | 0 =>
    ext j k
    simp only [spinOneMatrix_zero, spinOneMatrix_one, spinOneMatrix_two, show (0 : Fin 3) + 1 = 1
      from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    fin_cases j <;> fin_cases k <;> simp
  | 1 =>
    ext j k
    simp only [spinOneMatrix_zero, spinOneMatrix_one, spinOneMatrix_two, show (1 : Fin 3) + 1 = 2
      from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    fin_cases j <;> fin_cases k <;> simp
  | 2 =>
    ext j k
    simp only [spinOneMatrix_zero, spinOneMatrix_one, spinOneMatrix_two, show (2 : Fin 3) + 1 = 0
      from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    fin_cases j <;> fin_cases k <;> simp

/-- The square of the total spin of a particle of spin one, the sum of the squares of the spin-one
matrices along the three coordinate axes, is `2 = j (j + 1)` times the identity, for `j = 1`. -/
lemma sum_spinOneMatrix_mul_self : ∑ i, spinOneMatrix i * spinOneMatrix i = (2 : ℂ) • 1 := by
  ext j k
  simp only [Fin.sum_univ_three, spinOneMatrix_zero, spinOneMatrix_one, spinOneMatrix_two]
  fin_cases j <;> fin_cases k <;> simp <;> ring

/-!

## C. Polarizations of definite spin along the z axis

-/

/-- The polarization vector along the z axis has spin component `0` along this axis. -/
lemma spinOneMatrix_two_mulVec_single_two : spinOneMatrix 2 *ᵥ Pi.single 2 1 = 0 := by
  ext j
  rw [spinOneMatrix_two]
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- The circular polarization vector `![1, s * I, 0]`, with the sign `s = ± 1` and `I` the
imaginary unit, has spin component `s` along the z axis. -/
lemma spinOneMatrix_two_mulVec_one_I_zero (s : ℤˣ) :
    spinOneMatrix 2 *ᵥ ![1, s * I, 0] = (s : ℂ) • ![1, s * I, 0] := by
  ext j
  rw [spinOneMatrix_two]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-!

## D. The spin expectation value of a polarization vector

-/

/-- For a polarization vector `v`, the quantity `star v ⬝ᵥ (spinOneMatrix i *ᵥ v)` is the
component `i` of `I (v ⨯₃ star v)`, with `I` the imaginary unit. For `v` of unit length it is the
expectation value of the spin along the coordinate axis `i`. -/
lemma star_dotProduct_spinOneMatrix_mulVec (v : Fin 3 → ℂ) (i : Fin 3) :
    star v ⬝ᵥ (spinOneMatrix i *ᵥ v) = I * (v ⨯₃ star v) i := by
  match i with
  | 0 => simp [spinOneMatrix_zero, mulVec, dotProduct, cross_apply, Fin.sum_univ_three]; ring
  | 1 => simp [spinOneMatrix_one, mulVec, dotProduct, cross_apply, Fin.sum_univ_three]; ring
  | 2 => simp [spinOneMatrix_two, mulVec, dotProduct, cross_apply, Fin.sum_univ_three]; ring

/-- A linear polarization, a polarization vector with real components `w`, has spin expectation
value zero along every coordinate axis `i`. -/
lemma star_dotProduct_spinOneMatrix_mulVec_ofReal (w : Fin 3 → ℝ) (i : Fin 3) :
    star (fun j => (w j : ℂ)) ⬝ᵥ (spinOneMatrix i *ᵥ fun j => (w j : ℂ)) = 0 := by
  have h : star (fun j => (w j : ℂ)) = fun j => (w j : ℂ) := funext fun j => by simp
  rw [star_dotProduct_spinOneMatrix_mulVec, h, cross_self, Pi.zero_apply, mul_zero]

/-!

## E. Rotations

-/

/-- The spin of a particle of spin one along a vector `u` is the imaginary unit `I` times the cross
product matrix of `u`, with complex entries. -/
lemma sum_smul_spinOneMatrix (u : Fin 3 → ℝ) :
    ∑ i, (u i : ℂ) • spinOneMatrix i = I • (crossProductMatrix u).map ofRealHom := by
  ext j k
  simp only [Fin.sum_univ_three, spinOneMatrix_zero, spinOneMatrix_one, spinOneMatrix_two]
  fin_cases j <;> fin_cases k <;> simp [crossProductMatrix] <;> ring

/-- The spin along a unit vector `u` generates the rotations about `u`. The exponential of
`-(θ * I)` times the spin along `u`, with `I` the imaginary unit, is Rodrigues' rotation matrix
for the rotation by the angle `θ` about `u`. -/
lemma exp_neg_mul_I_smul_sum_smul_spinOneMatrix {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • spinOneMatrix i) =
      (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • (crossProductMatrix u).map ofRealHom +
        ((1 - Real.cos θ : ℝ) : ℂ) • vecMulVec (fun i => (u i : ℂ)) fun i => (u i : ℂ) := by
  have h : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu
  have hK : -(θ * I) • ∑ i, (u i : ℂ) • spinOneMatrix i =
      θ • (crossProductMatrix u).map ofRealHom := by
    rw [sum_smul_spinOneMatrix, smul_smul, ← Complex.coe_smul]
    congr 1
    linear_combination (-θ : ℂ) * I_sq
  have h3 : ((crossProductMatrix u).map ofRealHom) ^ 3 = -(crossProductMatrix u).map ofRealHom := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, crossProductMatrix_pow_three, h, neg_smul, one_smul,
      map_neg]
  have h2 : ((crossProductMatrix u).map ofRealHom) ^ 2 =
      vecMulVec (fun i => (u i : ℂ)) (fun i => (u i : ℂ)) - 1 := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, sq, crossProductMatrix_mul_self, h, one_smul,
      map_sub, map_one]
    ext j k
    simp [vecMulVec_apply]
  rw [hK, NormedSpace.exp_smul_of_pow_three_eq_neg h3, h2, ← Complex.coe_smul,
    ← Complex.coe_smul]
  module

/-- A rotation matrix `R` turns the spin along a vector `u` into the spin along the rotated vector
`R *ᵥ u`. The rotation acts on the spin-one matrices by conjugation, with `R` read as a complex
matrix. -/
lemma map_mul_sum_smul_spinOneMatrix_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    R.map ofRealHom * (∑ i, (u i : ℂ) • spinOneMatrix i) * (R.map ofRealHom)ᵀ =
      ∑ i, ((R *ᵥ u) i : ℂ) • spinOneMatrix i := by
  rw [sum_smul_spinOneMatrix, sum_smul_spinOneMatrix, Matrix.mul_smul, Matrix.smul_mul,
    ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, mul_crossProductMatrix_mul_transpose hR]

/-- The spin-one matrices transform as a vector under rotations. Conjugating the spin-one matrix
along the axis `i` by a rotation matrix `R` gives the sum over the axes `j` of the entry of `R` in
row `j` and column `i` times the spin-one matrix along the axis `j`. -/
lemma map_mul_spinOneMatrix_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    R.map ofRealHom * spinOneMatrix i * (R.map ofRealHom)ᵀ =
      ∑ j, (R j i : ℂ) • spinOneMatrix j := by
  simpa [Pi.single_apply, mulVec_single_one] using
    map_mul_sum_smul_spinOneMatrix_mul_transpose hR (Pi.single i 1)

/-!

## F. The spin matrices of spin states

-/

/-- The change to the spherical basis turns the spin-one matrices of polarization vectors into the
spin matrices of spin `1` on spin states, along each coordinate axis `i`. -/
lemma _root_.Matrix.sphericalBasisMatrix_mul_spinOneMatrix (i : Fin 3) :
    Matrix.sphericalBasisMatrix * spinOneMatrix i =
      spinMatrix 2 i * Matrix.sphericalBasisMatrix := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  ext j k
  match i with
  | 0 =>
    fin_cases j <;> fin_cases k <;>
      simp [spinOneMatrix_zero, spinMatrix_zero_apply,
        Matrix.sphericalBasisMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring_nf <;> simp only [hs, I_sq] <;> ring
  | 1 =>
    fin_cases j <;> fin_cases k <;>
      simp [spinOneMatrix_one, spinMatrix_one_apply,
        Matrix.sphericalBasisMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring_nf <;> simp only [hs]
  | 2 =>
    fin_cases j <;> fin_cases k <;>
      simp [spinOneMatrix_two, spinMatrix_two,
        Matrix.sphericalBasisMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring_nf <;> simp only [I_sq]

end lorentzAlgebra
