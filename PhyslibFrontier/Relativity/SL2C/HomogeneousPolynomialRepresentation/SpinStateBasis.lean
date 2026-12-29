/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Mathematics.ForMathlib.Topology.Algebra.MvPolynomial
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.Irreducible
/-!

# The orthonormal basis of spin states

## i. Overview

The spin `n / 2` representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` acts on the
homogeneous polynomials of degree `n` in two variables `X 0` and `X 1`. In quantum mechanics the
`2 j + 1` spin states of a particle of spin `j = n / 2` need an inner product. Rotations must keep
it, so that they act by unitary operators. In this module we give the standard basis of spin
states that is orthonormal for this inner product. We prove that every `SU(2)` matrix, a lifted
rotation, acts on this basis by a unitary matrix.

The basis vector with index `k` is `X 0 ^ (n - k) * X 1 ^ k / √((n - k)! * k!)`. It is the state of
spin component `n / 2 - k` along the z axis, the state `|j, n / 2 - k⟩`. Declaring these states
orthonormal gives the inner product `star f ⬝ᵥ g = ∑ k, star (f k) * g k` of two states with
coordinates `f k` and `g k` in this basis. Here `star` is complex conjugation. This inner product
gives the monomial `X 0 ^ a * X 1 ^ b` the squared length `a! * b!`, and different monomials are
orthogonal. It is `n!` times the Bombieri inner product of homogeneous polynomials. The factorials
are needed: with the monomials themselves orthonormal, the rotations about the x and y axes would
not be unitary.

The proof of unitarity uses the rotated spin-up states. The basis vector with index `0` is the
state of spin component `j` along the z axis. A matrix `A` sends it to the state with amplitude
`√(choose n l) * A.1 0 0 ^ (n - l) * A.1 1 0 ^ l` on the basis vector with index `l`. By the
binomial theorem the overlap of two such states, for the matrices `A` and `B`, is
`((star A.1 * B.1) 0 0) ^ n`. Here `(star A.1 * B.1) 0 0` is the overlap of the spin one-half
states `A ψ` and `B ψ`, for the spin-up spinor `ψ`. Multiplying both `A` and `B` on the left by an
`SU(2)` matrix does not change it. The rotated spin-up states span all the spin states, by the
irreducibility of the representation under rotations. So rotations keep the overlap of any two
states, and act by unitary matrices.

The entries of the matrix of `A` in this basis are polynomials in the entries of `A`, so they
depend continuously on `A`. For spin one-half the matrix is `A` itself. For spin one we write the
polynomial with given coordinates as a symmetric two by two matrix of components. This is used to
identify spin one with the rotation of polarization vectors. These results give the
unitary spin `j` representation of the massive little group on a Hilbert space,
`Lorentz.Vector.spinRepresentation`.

## ii. Key results

- `Lorentz.SL2C.spinStateBasis` : the orthonormal basis of spin states.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_rotationAxis_two_spinStateBasis` : its vectors
  have definite spin along the z axis.
- `Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_mul_inv` and
  `Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_inv_mul` : the matrices of `A` and
  `A⁻¹` in this basis are inverse to each other.
- `spinStateBasis_repr_homogeneousPolynomialRepresentation_spinStateBasis_zero` : the amplitudes of
  a rotated spin-up state (in the namespace `Lorentz.SL2C`, like the other key results).
- the overlap of two rotated spin-up states, in the namespace `Lorentz.SL2C`:
  `star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation_spinStateBasis_zero`
- `Lorentz.SL2C.span_homogeneousPolynomialRepresentation_spinStateBasis_zero_eq_top` : the
  rotated spin-up states span all the spin states.
- `star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation` : rotations keep
  the overlap of any two spin states (in the namespace `Lorentz.SL2C`).
- `Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup` : every `SU(2)`
  matrix acts on the basis of spin states by a unitary matrix.
- `Lorentz.SL2C.continuous_toMatrix_homogeneousPolynomialRepresentation` : this matrix depends
  continuously on the `SL(2, ℂ)` matrix.
- `Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_one_eq_coe` : for spin one-half it
  is the `SL(2, ℂ)` matrix itself.
- `Lorentz.SL2C.coe_spinStateBasis_two_equivFun_symm` : for spin one, the matrix of components of
  the polynomial with given coordinates.

## iii. Table of contents

- A. The basis of spin states
- B. Rotated spin-up states
- C. Unitarity
- D. Continuity
- E. Spin one-half
- F. Spin one

## iv. References

* Wikipedia, Bombieri norm, section Bombieri scalar product for homogeneous polynomials, the inner
  product in which different monomials are orthogonal, with `‖X 0 ^ a * X 1 ^ b‖² = a! b! / n!`.
  <https://en.wikipedia.org/wiki/Bombieri_norm#Bombieri_scalar_product_for_homogeneous_polynomials>.
  [ref: wikipedia_bombieri_norm]
* Wikipedia, Bombieri norm, section Invariance by isometry, the invariance of this inner product
  under unitary changes of the variables.
  <https://en.wikipedia.org/wiki/Bombieri_norm#Invariance_by_isometry>.
  [ref: wikipedia_bombieri_norm]
* Wikipedia, Representation theory of SU(2), section Action on polynomials, the realization of
  the spin `n / 2` representations on homogeneous polynomials of degree `n` in two variables.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups MvPolynomial

/-!

## A. The basis of spin states

-/

/-- The orthonormal basis of the spin states of a particle of spin `n / 2`. Its vector with index
`k = 0, 1, …, n` is the monomial `X 0 ^ (n - k) * X 1 ^ k` divided by `√((n - k)! * k!)`. It is the
state of spin component `n / 2 - k` along the z axis. The factorials make the rotations unitary in
this basis (`toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup`). -/
noncomputable def spinStateBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℂ (homogeneousSubmodule (Fin 2) ℂ n) :=
  (homogeneousSubmoduleFinTwoBasis ℂ n).unitsSMul fun k =>
    Units.mk0 (((√(((n - k).factorial * (k : ℕ).factorial : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))))))

/-- The basis vector with index `k` is the monomial basis vector `X 0 ^ (n - k) * X 1 ^ k` divided
by `√((n - k)! * k!)`. -/
lemma spinStateBasis_apply (n : ℕ) (k : Fin (n + 1)) :
    spinStateBasis n k =
      (((√(((n - k).factorial * (k : ℕ).factorial : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        homogeneousSubmoduleFinTwoBasis ℂ n k := by
  rw [spinStateBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]

/-- The basis vector with index `0`, the state of spin component `n / 2` along the z axis, is the
monomial `X 0 ^ n` divided by `√(n!)`. -/
lemma spinStateBasis_zero (n : ℕ) :
    spinStateBasis n 0 =
      (((√(n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • homogeneousSubmoduleFinTwoBasis ℂ n 0 := by
  rw [spinStateBasis_apply]
  simp

/-- The coordinate of a state along the basis vector with index `k` is its coordinate along the
monomial `X 0 ^ (n - k) * X 1 ^ k`, times `√((n - k)! * k!)`. -/
lemma spinStateBasis_repr_apply (n : ℕ) (f : homogeneousSubmodule (Fin 2) ℂ n)
    (k : Fin (n + 1)) :
    (spinStateBasis n).repr f k =
      (√(((n - k).factorial * (k : ℕ).factorial : ℕ) : ℝ) : ℂ) *
        (homogeneousSubmoduleFinTwoBasis ℂ n).repr f k := by
  rw [spinStateBasis, Module.Basis.repr_unitsSMul, Units.smul_def, Units.val_inv_eq_inv_val,
    Units.val_mk0, smul_eq_mul, ← Complex.ofReal_inv, inv_inv]

/-- The basis vectors are states of definite spin along the z axis. The lifted rotation by the angle
`θ` about the z axis multiplies the basis vector with index `k` by the phase
`exp(((2 k - n) θ / 2) I)`. Here `I` is the imaginary unit. A state of spin component `m` along the
z axis picks up `exp(-I m θ)`, so this basis vector has spin component `n / 2 - k`. -/
lemma homogeneousPolynomialRepresentation_rotationAxis_two_spinStateBasis (n : ℕ) (θ : ℝ)
    (k : Fin (n + 1)) :
    homogeneousPolynomialRepresentation n (rotationAxis 2 θ) (spinStateBasis n k) =
      Complex.exp (((2 * k - n) * θ / 2 : ℝ) * Complex.I) • spinStateBasis n k := by
  rw [spinStateBasis_apply, map_smul,
    homogeneousPolynomialRepresentation_rotationAxis_two_homogeneousSubmoduleFinTwoBasis,
    smul_comm]

/-- The matrix of an `SL(2, ℂ)` matrix `A` in the basis of spin states times the matrix of its
inverse is the identity. -/
lemma toMatrix_homogeneousPolynomialRepresentation_mul_inv (n : ℕ) (A : SL(2, ℂ)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n A) *
      LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n A⁻¹) = 1 := by
  rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]

/-- The matrix of the inverse of an `SL(2, ℂ)` matrix `A` in the basis of spin states times the
matrix of `A` is the identity. -/
lemma toMatrix_homogeneousPolynomialRepresentation_inv_mul (n : ℕ) (A : SL(2, ℂ)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n A⁻¹) *
      LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n A) = 1 := by
  rw [← LinearMap.toMatrix_mul, ← map_mul, inv_mul_cancel, map_one, LinearMap.toMatrix_one]

/-!

## B. Rotated spin-up states

-/

/-- The matrix `A` sends the state of spin component `n / 2` along the z axis, the basis vector
with index `0`, to a superposition of the spin states. Its amplitude on the basis vector with index
`l` is `√(choose n l) * A.1 0 0 ^ (n - l) * A.1 1 0 ^ l`. -/
lemma spinStateBasis_repr_homogeneousPolynomialRepresentation_spinStateBasis_zero (n : ℕ)
    (A : SL(2, ℂ)) (l : Fin (n + 1)) :
    (spinStateBasis n).repr (homogeneousPolynomialRepresentation n A (spinStateBasis n 0)) l =
      (√(n.choose l : ℝ) : ℂ) * A.1 0 0 ^ (n - l) * A.1 1 0 ^ (l : ℕ) := by
  have hl : (l : ℕ) ≤ n := Nat.lt_succ_iff.1 l.2
  have hc : (0 : ℝ) < n.choose l := Nat.cast_pos.2 (Nat.choose_pos hl)
  have ha : (0 : ℝ) < ((n - l).factorial * (l : ℕ).factorial : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hfac : (n.factorial : ℝ) = ((n - l).factorial * (l : ℕ).factorial : ℕ) * n.choose l := by
    rw [← Nat.choose_mul_factorial_mul_factorial hl]
    push_cast
    ring
  have hreal : √(((n - l).factorial * (l : ℕ).factorial : ℕ) : ℝ) * (√(n.factorial : ℝ))⁻¹ *
      n.choose l = √(n.choose l : ℝ) := by
    rw [hfac, Real.sqrt_mul ha.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 ha),
      one_mul, inv_mul_eq_div, Real.div_sqrt]
  rw [spinStateBasis_repr_apply, spinStateBasis_zero, map_smul,
    homogeneousPolynomialRepresentation_homogeneousSubmoduleFinTwoBasis_zero, map_smul,
    smul_apply, Module.Basis.repr_sum_self]
  rw [← hreal, smul_eq_mul]
  push_cast
  ring

/-- The overlap of the state of spin component `n / 2` along the z axis transformed by the matrix
`A` with the same state transformed by the matrix `B`. It is the sum over the basis of the complex
conjugate amplitudes of the first state times the amplitudes of the second. It equals
`((star A.1 * B.1) 0 0) ^ n`. Here `(star A.1 * B.1) 0 0` is the overlap of the spin-up spinor
transformed by `A` with the spin-up spinor transformed by `B`. -/
lemma
    star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation_spinStateBasis_zero
    (n : ℕ) (A B : SL(2, ℂ)) :
    star ((spinStateBasis n).equivFun
        (homogeneousPolynomialRepresentation n A (spinStateBasis n 0))) ⬝ᵥ
      (spinStateBasis n).equivFun
        (homogeneousPolynomialRepresentation n B (spinStateBasis n 0)) =
      ((star A.1 * B.1) 0 0) ^ n := by
  simp only [dotProduct, Pi.star_apply, Module.Basis.equivFun_apply,
    spinStateBasis_repr_homogeneousPolynomialRepresentation_spinStateBasis_zero]
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply,
    add_comm (star (A.1 0 0) * B.1 0 0), add_pow, Finset.sum_range]
  refine Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => ?_
  have hc : ((√(n.choose l : ℝ) : ℝ) : ℂ) * (√(n.choose l : ℝ) : ℝ) = n.choose l := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
  linear_combination ((starRingEnd ℂ) (A.1 0 0) ^ (n - l) * (starRingEnd ℂ) (A.1 1 0) ^ (l : ℕ) *
    B.1 0 0 ^ (n - l) * B.1 1 0 ^ (l : ℕ)) * hc

/-- Every spin state is a superposition of rotated spin-up states. The states obtained from the
state of spin component `n / 2` along the z axis by `SU(2)` matrices span all the spin states. They
span a subspace kept by rotations, which is everything by irreducibility. -/
lemma span_homogeneousPolynomialRepresentation_spinStateBasis_zero_eq_top (n : ℕ) :
    Submodule.span ℂ {f | ∃ A : SL(2, ℂ), A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      homogeneousPolynomialRepresentation n A (spinStateBasis n 0) = f} = ⊤ := by
  set S := {f | ∃ A : SL(2, ℂ), A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    homogeneousPolynomialRepresentation n A (spinStateBasis n 0) = f}
  have hinv (A : SL(2, ℂ)) (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (f)
      (hf : f ∈ Submodule.span ℂ S) :
      homogeneousPolynomialRepresentation n A f ∈ Submodule.span ℂ S := by
    refine (Submodule.span_le.2 fun g hg => ?_ :
      Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (homogeneousPolynomialRepresentation n A)) hf
    obtain ⟨B, hB, rfl⟩ := hg
    exact Submodule.subset_span ⟨A * B, mul_mem hA hB, by rw [map_mul, mul_apply_eq_comp]⟩
  have h0 : spinStateBasis n 0 ∈ Submodule.span ℂ S :=
    Submodule.subset_span ⟨1, one_mem _, by rw [map_one, one_apply_eq_self]⟩
  rcases
    eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_homogeneousPolynomialRepresentation_apply_mem
      n _ hinv with h | h
  · rw [h, Submodule.mem_bot] at h0
    exact absurd h0 ((spinStateBasis n).ne_zero 0)
  · exact h

/-!

## C. Unitarity

-/

/-- An `SU(2)` matrix `A` keeps the overlap of any two spin states. The overlap is the sum over the
basis of spin states of the complex conjugate coordinates of the first state times the coordinates
of the second. -/
lemma star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation (n : ℕ)
    {A : SL(2, ℂ)} (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (f g : homogeneousSubmodule (Fin 2) ℂ n) :
    star ((spinStateBasis n).equivFun (homogeneousPolynomialRepresentation n A f)) ⬝ᵥ
      (spinStateBasis n).equivFun (homogeneousPolynomialRepresentation n A g) =
      star ((spinStateBasis n).equivFun f) ⬝ᵥ (spinStateBasis n).equivFun g := by
  let φ (T : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ n)) :
      homogeneousSubmodule (Fin 2) ℂ n →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    (WithLp.linearEquiv 2 ℂ (Fin (n + 1) → ℂ)).symm.toLinearMap ∘ₗ
      (spinStateBasis n).equivFun.toLinearMap ∘ₗ T
  have hF (T : Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ n)) (f g) :
      ((innerₛₗ ℂ).comp (φ T)).compl₂ (φ T) f g =
        star ((spinStateBasis n).equivFun (T f)) ⬝ᵥ (spinStateBasis n).equivFun (T g) := by
    simp only [φ, LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply,
      LinearEquiv.coe_toLinearMap, WithLp.coe_symm_linearEquiv, EuclideanSpace.inner_toLp_toLp,
      dotProduct_comm]
  have hspan := span_homogeneousPolynomialRepresentation_spinStateBasis_zero_eq_top n
  have hov :=
    star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation_spinStateBasis_zero
  have h : ((innerₛₗ ℂ).comp (φ (homogeneousPolynomialRepresentation n A))).compl₂
      (φ (homogeneousPolynomialRepresentation n A)) = ((innerₛₗ ℂ).comp (φ 1)).compl₂ (φ 1) :=
    LinearMap.ext_on hspan fun f hf => LinearMap.ext_on hspan fun g hg => by
      obtain ⟨B, hB, rfl⟩ := hf
      obtain ⟨B', hB', rfl⟩ := hg
      rw [hF, hF, one_apply_eq_self, one_apply_eq_self, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, ← map_mul, ← map_mul, hov, hov, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, star_mul, mul_assoc, ← mul_assoc (star A.1),
        Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 hA).1, one_mul]
  simpa only [hF, one_apply_eq_self] using LinearMap.congr_fun₂ h f g

/-- The spin `n / 2` representation is unitary under rotations. The matrix of an `SU(2)` matrix `A`
in the orthonormal basis of spin states is a unitary matrix. -/
lemma toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup (n : ℕ) {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
      (homogeneousPolynomialRepresentation n A) ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  refine Matrix.ext fun k l => ?_
  have h := star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation n hA
    (spinStateBasis n k) (spinStateBasis n l)
  simp only [dotProduct, Pi.star_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, LinearMap.toMatrix_apply, h]
  rw [Finset.sum_eq_single k (fun x _ hx => by simp [Finsupp.single_apply, Ne.symm hx]) (by simp),
    Finsupp.single_eq_same, star_one, one_mul, Finsupp.single_apply, Matrix.one_apply]

/-!

## D. Continuity

-/

/-- The matrix of the spin `n / 2` representation in the basis of spin states depends continuously
on the `SL(2, ℂ)` matrix `A`. Its entries are polynomials in the entries of `A`. -/
lemma continuous_toMatrix_homogeneousPolynomialRepresentation (n : ℕ) :
    Continuous fun A : SL(2, ℂ) => LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
      (homogeneousPolynomialRepresentation n A) := by
  have hf (i : Fin 2) (s : Fin 2 →₀ ℕ) : Continuous fun A : SL(2, ℂ) =>
      (∑ j, A.1 j i • (X j : MvPolynomial (Fin 2) ℂ)).coeff s := by
    simp only [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    fun_prop
  refine continuous_pi fun k => continuous_pi fun l => ?_
  simp only [LinearMap.toMatrix_apply, spinStateBasis_repr_apply,
    homogeneousSubmoduleFinTwoBasis_repr_apply, coe_homogeneousPolynomialRepresentation_apply]
  exact continuous_const.mul (continuous_coeff_aeval hf _ _)

/-!

## E. Spin one-half

-/

/-- For spin one-half, `n = 1`, the matrix of the representation in the basis of spin states is
the `SL(2, ℂ)` matrix `A` itself. The basis vectors are the variables `X 0` and `X 1`, spin up and
spin down along the z axis. -/
lemma toMatrix_homogeneousPolynomialRepresentation_one_eq_coe (A : SL(2, ℂ)) :
    LinearMap.toMatrix (spinStateBasis 1) (spinStateBasis 1)
      (homogeneousPolynomialRepresentation 1 A) = A.1 := by
  have h : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 :=
    (Finsupp.single_left_injective one_ne_zero).ne (by decide)
  ext k l
  rw [LinearMap.toMatrix_apply, spinStateBasis_repr_apply,
    homogeneousSubmoduleFinTwoBasis_repr_apply, coe_homogeneousPolynomialRepresentation_apply,
    spinStateBasis_apply, Submodule.coe_smul, coe_homogeneousSubmoduleFinTwoBasis]
  fin_cases k <;> fin_cases l <;> simp [coeff_X, h, h.symm]

/-!

## F. Spin one

-/

/-- The spin-one state with coordinates `v` in the basis of spin states is the polynomial
`∑ i, ∑ j, N i j • (X i * X j)` with the symmetric matrix of components
`N = !![v 0 / √2, v 1 / 2; v 1 / 2, v 2 / √2]`. -/
lemma coe_spinStateBasis_two_equivFun_symm (v : Fin 3 → ℂ) :
    ((spinStateBasis 2).equivFun.symm v : MvPolynomial (Fin 2) ℂ) =
      ∑ i, ∑ j, !![v 0 / ((√2 : ℝ) : ℂ), v 1 / 2; v 1 / 2, v 2 / ((√2 : ℝ) : ℂ)] i j •
        (X i * X j) := by
  simp only [Module.Basis.equivFun_symm_apply, spinStateBasis_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, smul_smul]
  simp [Nat.factorial, div_eq_mul_inv, mul_comm (X 1 : MvPolynomial (Fin 2) ℂ) (X 0),
    coe_homogeneousSubmoduleFinTwoBasis, pow_two]
  module

end SL2C

end Lorentz
