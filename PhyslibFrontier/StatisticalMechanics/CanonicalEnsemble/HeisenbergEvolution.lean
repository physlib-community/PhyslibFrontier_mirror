/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Trace
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.GibbsDensityMatrix
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.ToFiniteTarget

/-!
# Heisenberg evolution of a finite canonical ensemble

## i. Overview

In the Heisenberg picture an observable `A` evolves in time `t` as `e^{itH/ℏ} A e^{-itH/ℏ}`,
where `H` is the Hamiltonian. For a system with finitely many microstates this formula also
makes sense at complex times. As in `hamiltonianMatrix`, the microstates label an orthonormal
energy eigenbasis. At real times the evolution is conjugation by the unitary time evolution
operator of the quantum system `toFiniteTarget` of the ensemble. At complex times the matrix
elements of an observable are analytic, and they grow at most exponentially with the imaginary
part of the time.

Thermal equilibrium is a statement about this evolution. The Gibbs state does not change in
time. Moreover, moving an observable from the left to the right of another inside a thermal
correlation shifts its time by the imaginary amount `iℏβ`, where `β` is the inverse
temperature. This is the KMS condition, named after Kubo, Martin and Schwinger. For infinite
systems it replaces the Gibbs density matrix as the definition of equilibrium, following Haag,
Hugenholtz and Winnink.

Birke and Fröhlich use units with `ℏ = 1`. We keep `ℏ`, so the imaginary time shift is `iℏβ`.

Two independent systems do not exchange energy, so each evolves on its own. The Kronecker product
`A ⊗ₖ B` of an operator `A` of the first system and `B` of the second evolves to the Kronecker
product of the evolved operators.

## ii. Key results

* `heisenbergEvolution` is the time evolution of observables at complex time.
* `toEuclideanCLM_heisenbergEvolution` relates it to the time evolution operator.
* `heisenbergEvolution_add` is the group law of the evolution.
* `norm_heisenbergEvolution_apply_le` bounds the matrix elements at complex time.
* `differentiable_heisenbergEvolution` says that an evolved observable is analytic in the complex
  time.
* `differentiable_apply_heisenbergEvolution` and `isBounded_apply_heisenbergEvolution` say that
  expectation values of an evolved observable are analytic in the complex time, and bounded on
  each strip of complex times.
* `trace_gibbsDensityMatrix_mul_heisenbergEvolution` says that thermal expectations are
  stationary.
* `kms_condition` is the KMS condition for the Gibbs state.
* `heisenbergEvolution_kronecker` says that two independent systems evolve independently.

## iii. Table of contents

- A. Heisenberg evolution
- B. Conserved quantities
- C. Thermal equilibrium
- D. Two independent systems
- E. Independent copies

## iv. References

* Wikipedia contributors, KMS state, introduction, which credits the condition to Kubo (1957) and
  Martin and Schwinger (1959).
  <https://en.wikipedia.org/wiki/KMS_state>. [ref: wikipedia_kms_state]
* R. Kubo, Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and Simple
  Applications to Magnetic and Conduction Problems, J. Phys. Soc. Jpn. 12 (1957), pp. 570–586,
  abstract (the quantum-mechanical correlation functions of a system and the relations between
  them). <https://doi.org/10.1143/JPSJ.12.570>. [ref: kubo_1957]
* P. C. Martin and J. Schwinger, Theory of Many-Particle Systems. I, Phys. Rev. 115 (1959),
  pp. 1342–1373, third section (time-dependent Green's functions) and fifth section (their boundary
  conditions), as numbered in the abstract. <https://doi.org/10.1103/PhysRev.115.1342>.
  [ref: martin_schwinger_1959]
* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the Heisenberg evolution
  of observables) and [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the
  KMS condition for a finite system). [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., Section 2.2,
  [equation (2.8)](https://arxiv.org/html/math-ph/0204023v1#S2.E8) (the KMS condition as the
  characterisation of equilibrium for infinite systems). [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., Section 1 (the KMS condition as a characterisation of
  thermal equilibrium, credited to Kubo and to Martin and Schwinger).
  <https://ar5iv.labs.arxiv.org/html/math-ph/0204023#S1>. [ref: birke_frohlich_kms]
* R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical
  mechanics, Commun. Math. Phys. 5 (1967), pp. 215–236, abstract (the Kubo–Martin–Schwinger
  boundary condition for thermal equilibrium).
  <https://projecteuclid.org/euclid.cmp/1103840050>. [ref: haag_hugenholtz_winnink_1967]
-/

@[expose] public section

namespace CanonicalEnsemble

open Constants Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)

/-! ## A. Heisenberg evolution -/

/-- The Heisenberg-picture time evolution of observables at complex time `z`. It sends an
observable `A` to `e^{izH/ℏ} A e^{-izH/ℏ}`, where `H` is the Hamiltonian. This is conjugation by
the invertible matrix `e^{izH/ℏ}`, so it is an automorphism of the algebra of observables. -/
noncomputable def heisenbergEvolution (z : ℂ) : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ :=
  MulSemiringAction.toAlgEquiv ℂ _
    (ConjAct.toConjAct (Matrix.isUnit_exp ((I * z / ℏ) • 𝓒.hamiltonianMatrix)).unit)

/-- The Heisenberg evolution at complex time `z` conjugates an observable `A` by exponentials
of the Hamiltonian. -/
lemma heisenbergEvolution_eq_exp_mul_mul_exp (z : ℂ) (A : Matrix ι ι ℂ) :
    𝓒.heisenbergEvolution z A = NormedSpace.exp ((I * z / ℏ) • 𝓒.hamiltonianMatrix) * A *
      NormedSpace.exp (-(I * z / ℏ) • 𝓒.hamiltonianMatrix) := by
  simp [heisenbergEvolution, ConjAct.units_smul_def, Matrix.exp_neg]

/-- At a real time `t`, the Heisenberg evolution conjugates the operator of an observable `A`
by the time evolution operator of the quantum system of the ensemble. -/
lemma toEuclideanCLM_heisenbergEvolution (t : ℝ) (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (𝓒.heisenbergEvolution t A) =
      𝓒.toFiniteTarget.timeEvolution (-t) * Matrix.toEuclideanCLM (𝕜 := ℂ) A *
        𝓒.toFiniteTarget.timeEvolution t := by
  rw [toFiniteTarget_timeEvolution, toFiniteTarget_timeEvolution, ← map_mul, ← map_mul,
    heisenbergEvolution_eq_exp_mul_mul_exp]
  simp only [ofReal_neg, mul_neg, neg_div, neg_neg]

/-- The matrix element of an evolved observable between the energy eigenstates of the
microstates `i` and `j` oscillates with the Bohr frequency `(E_i - E_j) / ℏ`, where `E_i` and
`E_j` are the energies of these microstates. -/
lemma heisenbergEvolution_apply (z : ℂ) (A : Matrix ι ι ℂ) (i j : ι) :
    𝓒.heisenbergEvolution z A i j =
      exp (I * z * (𝓒.energy i - 𝓒.energy j) / ℏ) * A i j := by
  rw [heisenbergEvolution_eq_exp_mul_mul_exp, exp_smul_hamiltonianMatrix,
    exp_smul_hamiltonianMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
    ← Complex.exp_add]
  congr 2
  ring

/-- Each matrix element of an evolved observable is an analytic function of the complex time. -/
lemma differentiable_heisenbergEvolution_apply (A : Matrix ι ι ℂ) (i j : ι) :
    Differentiable ℂ fun z => 𝓒.heisenbergEvolution z A i j := by
  simp only [heisenbergEvolution_apply]
  fun_prop

open scoped Matrix.Norms.L2Operator in
/-- An observable evolved for the complex time `z` is an analytic function of `z`, for the
operator norm on matrices. -/
lemma differentiable_heisenbergEvolution (A : Matrix ι ι ℂ) :
    Differentiable ℂ fun z => 𝓒.heisenbergEvolution z A := by
  have h : (fun z => 𝓒.heisenbergEvolution z A) =
      fun z => ∑ i, ∑ j, 𝓒.heisenbergEvolution z A i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (𝓒.heisenbergEvolution z A)]
    simp [Matrix.smul_single]
  rw [h]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (𝓒.differentiable_heisenbergEvolution_apply A i j).smul_const _

/-- Evolution for the complex time `z` multiplies the matrix element between the energy
eigenstates of the microstates `i` and `j` by at most `e^{|Im z| |E_i - E_j| / ℏ}` in absolute
value, where `E_i` and `E_j` are the energies of these microstates. -/
lemma norm_heisenbergEvolution_apply_le (z : ℂ) (A : Matrix ι ι ℂ) (i j : ι) :
    ‖𝓒.heisenbergEvolution z A i j‖ ≤
      Real.exp (|z.im| * |𝓒.energy i - 𝓒.energy j| / ℏ) * ‖A i j‖ := by
  have hre : (I * z * (𝓒.energy i - 𝓒.energy j) / ℏ).re =
      -(z.im * (𝓒.energy i - 𝓒.energy j)) / ℏ := by
    rw [← ofReal_sub, div_ofReal_re]
    simp [mul_re]
  rw [heisenbergEvolution_apply, norm_mul, norm_exp, hre, ← abs_mul]
  gcongr
  · exact ℏ_pos.le
  · exact neg_le_abs _

/-- The transition operator `|i⟩⟨j|` between the energy eigenstates of the microstates `i` and `j`
oscillates with the Bohr frequency `(E_i - E_j) / ℏ`, where `E_i` and `E_j` are the energies of
these microstates. -/
lemma heisenbergEvolution_single (z : ℂ) (i j : ι) (c : ℂ) :
    𝓒.heisenbergEvolution z (Matrix.single i j c) =
      Matrix.single i j (exp (I * z * (𝓒.energy i - 𝓒.energy j) / ℏ) * c) := by
  ext k l
  rw [heisenbergEvolution_apply]
  by_cases hk : i = k <;> by_cases hl : j = l <;> simp [hk, hl]

/-- A linear functional `φ`, such as an expectation value, of an evolved observable is the sum of
its matrix elements in the energy eigenbasis, weighted by the values of `φ` on the transition
operators `|i⟩⟨j|`. -/
lemma apply_heisenbergEvolution_eq_sum (φ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (z : ℂ) (A : Matrix ι ι ℂ) :
    φ (𝓒.heisenbergEvolution z A) =
      ∑ i, ∑ j, 𝓒.heisenbergEvolution z A i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (𝓒.heisenbergEvolution z A)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- A linear functional `φ`, such as an expectation value, of an observable evolved for the
complex time `z` is an analytic function of `z`. -/
lemma differentiable_apply_heisenbergEvolution (φ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (A : Matrix ι ι ℂ) :
    Differentiable ℂ fun z => φ (𝓒.heisenbergEvolution z A) := by
  simp only [apply_heisenbergEvolution_eq_sum]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (𝓒.differentiable_heisenbergEvolution_apply A i j).mul_const _

/-- A linear functional `φ`, such as an expectation value, of an observable evolved for the
complex time `z` is bounded on the strip of complex times whose imaginary part lies between `0`
and `a`. -/
lemma isBounded_apply_heisenbergEvolution (φ : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (A : Matrix ι ι ℂ)
    (a : ℝ) : Bornology.IsBounded
      ((fun z => φ (𝓒.heisenbergEvolution z A)) '' (im ⁻¹' Set.uIcc 0 a)) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ i, ∑ j,
    Real.exp (|a| * |𝓒.energy i - 𝓒.energy j| / ℏ) * ‖A i j‖ * ‖φ (Matrix.single i j 1)‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have him : |z.im| ≤ |a| := by simpa using Set.abs_sub_left_of_mem_uIcc hz
  dsimp only
  rw [apply_heisenbergEvolution_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((𝓒.norm_heisenbergEvolution_apply_le z A i j).trans ?_)
    (norm_nonneg _)
  gcongr
  exact ℏ_pos.le

/-- Every observable evolves continuously in real time. -/
lemma continuous_heisenbergEvolution_ofReal (A : Matrix ι ι ℂ) :
    Continuous fun t : ℝ => 𝓒.heisenbergEvolution t A :=
  continuous_pi fun i => continuous_pi fun j =>
    (𝓒.differentiable_heisenbergEvolution_apply A i j).continuous.comp continuous_ofReal

/-- An observable does not change under evolution for zero time. -/
@[simp] lemma heisenbergEvolution_zero (A : Matrix ι ι ℂ) : 𝓒.heisenbergEvolution 0 A = A := by
  ext i j
  simp [heisenbergEvolution_apply]

/-- Evolving for the complex time `z + w` is evolving for `w` and then for `z`. -/
lemma heisenbergEvolution_add (z w : ℂ) (A : Matrix ι ι ℂ) :
    𝓒.heisenbergEvolution (z + w) A = 𝓒.heisenbergEvolution z (𝓒.heisenbergEvolution w A) := by
  ext i j
  simp only [heisenbergEvolution_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Evolution for the complex time `-z` undoes evolution for `z`. -/
lemma heisenbergEvolution_symm (z : ℂ) :
    (𝓒.heisenbergEvolution z).symm = 𝓒.heisenbergEvolution (-z) := by
  ext A : 1
  rw [AlgEquiv.symm_apply_eq, ← heisenbergEvolution_add, add_neg_cancel, heisenbergEvolution_zero]

/-- The adjoint of an observable evolved for complex time `z` is the adjoint observable
evolved for the conjugate time. -/
lemma conjTranspose_heisenbergEvolution (z : ℂ) (A : Matrix ι ι ℂ) :
    (𝓒.heisenbergEvolution z A).conjTranspose =
      𝓒.heisenbergEvolution (starRingEnd ℂ z) A.conjTranspose := by
  ext i j
  simp only [Matrix.conjTranspose_apply, heisenbergEvolution_apply, RCLike.star_def, map_mul,
    ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_sub, conj_I, conj_ofReal]
  ring

/-- Evolution for a real time `t` commutes with taking the adjoint, so self-adjoint observables
stay self-adjoint. -/
lemma conjTranspose_heisenbergEvolution_ofReal (t : ℝ) (A : Matrix ι ι ℂ) :
    (𝓒.heisenbergEvolution t A).conjTranspose = 𝓒.heisenbergEvolution t A.conjTranspose := by
  rw [conjTranspose_heisenbergEvolution, conj_ofReal]

/-! ## B. Conserved quantities -/

/-- An observable that is diagonal in the energy eigenbasis is conserved. -/
@[simp] lemma heisenbergEvolution_diagonal (z : ℂ) (d : ι → ℂ) :
    𝓒.heisenbergEvolution z (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j
  rw [heisenbergEvolution_apply]
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [Matrix.diagonal_apply_ne d hij]

/-- Energy is conserved. -/
@[simp] lemma heisenbergEvolution_hamiltonianMatrix (z : ℂ) :
    𝓒.heisenbergEvolution z 𝓒.hamiltonianMatrix = 𝓒.hamiltonianMatrix :=
  𝓒.heisenbergEvolution_diagonal z _

/-- The trace of an observable is conserved. -/
lemma trace_heisenbergEvolution (z : ℂ) (A : Matrix ι ι ℂ) :
    (𝓒.heisenbergEvolution z A).trace = A.trace :=
  Matrix.trace_map (𝓒.heisenbergEvolution z) A

/-! ## C. Thermal equilibrium -/

variable (kB : BoltzmannConstant) (T : Temperature)

/-- The Gibbs density matrix is conserved, so the Gibbs state is stationary. -/
@[simp] lemma heisenbergEvolution_gibbsDensityMatrix (z : ℂ) :
    𝓒.heisenbergEvolution z (𝓒.gibbsDensityMatrix kB T) = 𝓒.gibbsDensityMatrix kB T :=
  𝓒.heisenbergEvolution_diagonal z _

/-- The thermal expectation of an observable `A` does not depend on the time `z`. -/
lemma trace_gibbsDensityMatrix_mul_heisenbergEvolution (z : ℂ) (A : Matrix ι ι ℂ) :
    (𝓒.gibbsDensityMatrix kB T * 𝓒.heisenbergEvolution z A).trace =
      (𝓒.gibbsDensityMatrix kB T * A).trace := by
  rw [← 𝓒.trace_heisenbergEvolution z (𝓒.gibbsDensityMatrix kB T * A), map_mul,
    heisenbergEvolution_gibbsDensityMatrix]

variable [IsFinite 𝓒]

/-- Moving the Gibbs density matrix from the left to the right of an observable `A` evolves
`A` for the imaginary time `iℏβ`, where `β` is the inverse temperature. -/
lemma gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul (A : Matrix ι ι ℂ) :
    𝓒.gibbsDensityMatrix kB T * A =
      𝓒.heisenbergEvolution (I * ℏ * (T.β kB : ℝ)) A * 𝓒.gibbsDensityMatrix kB T := by
  have hβ : I * (I * ℏ * (T.β kB : ℝ)) / ℏ = (-(T.β kB : ℝ) : ℂ) := by
    field_simp [ℏ_ofReal_ne_zero]
    simp
  rw [gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix, heisenbergEvolution_eq_exp_mul_mul_exp,
    hβ, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
    neg_add_cancel, zero_smul, NormedSpace.exp_zero, mul_one]

/-- The Kubo–Martin–Schwinger (KMS) condition for the Gibbs state, due to Kubo (1957) and Martin and
Schwinger (1959). In a thermal correlation of the observable `A` at complex time `z` with the
observable `B`, moving `A` to the right of `B` shifts its time by `iℏβ`, where `β` is the inverse
temperature. This is equation (2.4) of Birke and Fröhlich, in units with `ℏ = 1`. -/
lemma kms_condition (z : ℂ) (A B : Matrix ι ι ℂ) :
    (𝓒.gibbsDensityMatrix kB T * (𝓒.heisenbergEvolution z A * B)).trace =
      (𝓒.gibbsDensityMatrix kB T *
        (B * 𝓒.heisenbergEvolution (z + I * ℏ * (T.β kB : ℝ)) A)).trace := by
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle (𝓒.gibbsDensityMatrix kB T) B, add_comm z,
    heisenbergEvolution_add, ← gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul]

/-! ## D. Two independent systems -/

open scoped Kronecker

variable {ι1 : Type} [Fintype ι1] [DecidableEq ι1] [MeasurableSpace ι1]
  (𝓒1 : CanonicalEnsemble ι1)

omit [IsFinite 𝓒] in
/-- For two independent systems, the Kronecker product `A ⊗ₖ B` of an operator `A` of the first
system and `B` of the second evolves to the Kronecker product of the evolved operators. -/
lemma heisenbergEvolution_kronecker (z : ℂ) (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ) :
    (𝓒 + 𝓒1).heisenbergEvolution z (A ⊗ₖ B) =
      𝓒.heisenbergEvolution z A ⊗ₖ 𝓒1.heisenbergEvolution z B := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [heisenbergEvolution_apply, Matrix.kronecker_apply, energy_add_apply]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## E. Independent copies -/

open Matrix

variable {n : ℕ}

omit [IsFinite 𝓒] in
/-- The complex Heisenberg evolution of a product of operators on independent copies
is the product of their separate evolutions. -/
lemma heisenbergEvolution_kroneckerPi (z : ℂ) (A : Fin n → Matrix ι ι ℂ) :
    (nsmul n 𝓒).heisenbergEvolution z (kroneckerPi A) =
      kroneckerPi (fun k => 𝓒.heisenbergEvolution z (A k)) := by
  ext i j
  simp only [heisenbergEvolution_apply, kroneckerPi_apply, energy_nsmul_apply,
    ofReal_sum, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_sub_distrib]

end CanonicalEnsemble
