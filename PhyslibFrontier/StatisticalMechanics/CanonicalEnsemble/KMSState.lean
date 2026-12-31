/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.KMSState
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HeisenbergDynamics

/-!
# KMS states of a finite canonical ensemble

## i. Overview

A Kubo–Martin–Schwinger (KMS) state is a thermal equilibrium state, characterized only through
the time evolution and the expectation values. Kubo (1957) and Martin and Schwinger (1959) found
the condition. Haag, Hugenholtz and Winnink (1967) proposed it as the definition of thermal
equilibrium. This file shows that the Heisenberg dynamics of an
ensemble with finitely many microstates has at most one KMS state at each inverse temperature `β`.

Every observable `B` is entire analytic for the Heisenberg dynamics. Its evolution extends to
every complex time `z` as `heisenbergEvolution z B`. So in a KMS state the general KMS identity on
entire analytic operators gives `ω(B A) = ω(A (heisenbergEvolution (iℏβ) B))`. Conversely, a state
with this identity for all observables is a KMS state. This is the KMS identity (2.4) of Birke and
Fröhlich, which characterizes the equilibrium states of a finite system.

Apply this to the transition operators `|i⟩⟨j|` between energy eigenstates. The off-diagonal ones
have expectation value zero. The occupations of two energy eigenstates have the ratio
`e^{-β(E_i - E_j)}`, the ratio of their Boltzmann factors. The occupations add up to one, so they
are fixed, and with them the state.

For two independent finite systems the joint KMS condition rules out correlations between
the systems. Conversely, a product state is in equilibrium if both systems are in equilibrium
at the same inverse temperature.

## ii. Key results

* `CanonicalEnsemble.isKMSState_add_iff` characterizes joint equilibrium of independent systems
  by equilibrium of each subsystem and factorization of joint expectations.

* `CanonicalEnsemble.extend_mul_eq_extend_mul_heisenbergEvolution` says that in a KMS state,
  moving an observable from the left to the right of another evolves it for the time `iℏβ`.
* `CanonicalEnsemble.isKMSState_iff_extend_mul_eq_extend_mul_heisenbergEvolution` says that this
  identity characterizes the KMS states.
* `CanonicalEnsemble.extend_single_self_eq_of_isKMSState` says that in a KMS state the
  occupations of the energy eigenstates have the ratios of their Boltzmann factors.
* `CanonicalEnsemble.eq_of_isKMSState` says that there is at most one KMS state at each inverse
  temperature.

## iii. Table of contents

- A. The KMS identity at imaginary time
- B. Uniqueness of the KMS state
- C. Equilibrium of two independent systems
- D. Independent copies

## iv. References

* R. Kubo, Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and Simple
  Applications to Magnetic and Conduction Problems, J. Phys. Soc. Jpn. 12 (1957), pp. 570–586,
  abstract (the quantum-mechanical correlation functions of a system and the relations between
  them). <https://doi.org/10.1143/JPSJ.12.570>. [ref: kubo_1957]
* P. C. Martin and J. Schwinger, Theory of Many-Particle Systems. I, Phys. Rev. 115 (1959),
  pp. 1342–1373, third section (time-dependent Green's functions) and fifth section (their boundary
  conditions), as numbered in the abstract. <https://doi.org/10.1103/PhysRev.115.1342>.
  [ref: martin_schwinger_1959]
* R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical
  mechanics, Commun. Math. Phys. 5 (1967), pp. 215–236, abstract (the Kubo–Martin–Schwinger
  boundary condition for thermal equilibrium).
  <https://projecteuclid.org/euclid.cmp/1103840050>. [ref: haag_hugenholtz_winnink_1967]
* L. Birke and J. Fröhlich, KMS, etc., §2.1,
  [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the KMS identity, there
  called the condition characterizing equilibrium states). [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Def. 5.3.1](https://doi.org/10.1007/978-3-662-03444-6_3) (the KMS condition
  on analytic elements). [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CanonicalEnsemble

open ProbabilisticTheory Constants Complex
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)
  {β : ℝ} {ω ω' : (ofCStarAlgebra (Matrix ι ι ℂ)).State}

/-! ## A. The KMS identity at imaginary time -/

/-- In a KMS state at inverse temperature `β` of the Heisenberg dynamics, moving the observable `B`
from the left to the right of the observable `A` evolves `B` for the imaginary time `iℏβ`. -/
lemma extend_mul_eq_extend_mul_heisenbergEvolution (h : 𝓒.heisenbergDynamics.IsKMSState β ω)
    (A B : Matrix ι ι ℂ) :
    ω.extend (B * A) = ω.extend (A * 𝓒.heisenbergEvolution (I * ℏ * β) B) :=
  (h.extend_mul_apply A (𝓒.differentiable_heisenbergEvolution B) fun _ => rfl).symm

/-- A state `ω` is a KMS state at inverse temperature `β` of the Heisenberg dynamics exactly when
moving any observable `B` from the left to the right of any observable `A` evolves `B` for the
imaginary time `iℏβ`. -/
lemma isKMSState_iff_extend_mul_eq_extend_mul_heisenbergEvolution :
    𝓒.heisenbergDynamics.IsKMSState β ω ↔
      ∀ A B, ω.extend (B * A) = ω.extend (A * 𝓒.heisenbergEvolution (I * ℏ * β) B) := by
  rw [CStarDynamicalSystem.isKMSState_iff_of_forall_isEntireAnalytic
    𝓒.isEntireAnalytic_heisenbergDynamics]
  refine ⟨fun h A B => (h A B _ (𝓒.differentiable_heisenbergEvolution B) fun _ => rfl).symm,
    fun h A B f hf hfB => ?_⟩
  rw [CStarDynamicalSystem.eq_of_differentiable hf hfB (𝓒.differentiable_heisenbergEvolution B)
    fun _ => rfl]
  exact (h A B).symm

/-! ## B. Uniqueness of the KMS state -/

variable {φ : Matrix ι ι ℂ →ₗ[ℂ] ℂ}

lemma apply_single_eq_zero_of_mul_eq
    (h : ∀ A B, φ (B * A) = φ (A * 𝓒.heisenbergEvolution (I * ℏ * β) B)) {i j : ι}
    (hij : i ≠ j) : φ (Matrix.single i j 1) = 0 := by
  simpa [heisenbergEvolution_single, hij.symm] using
    h (Matrix.single i j 1) (Matrix.single i i 1)

lemma apply_single_self_eq_of_mul_eq
    (h : ∀ A B, φ (B * A) = φ (A * 𝓒.heisenbergEvolution (I * ℏ * β) B)) (i j : ι) :
    φ (Matrix.single i i 1) =
      exp (-(β * (𝓒.energy i - 𝓒.energy j))) * φ (Matrix.single j j 1) := by
  have hexp : I * (I * ℏ * β) * (𝓒.energy i - 𝓒.energy j) / ℏ =
      -(β * (𝓒.energy i - 𝓒.energy j)) := by
    field_simp [ℏ_ofReal_ne_zero]
    simp
  have h' := h (Matrix.single j i 1)
    (Matrix.single i j 1)
  rwa [Matrix.single_mul_single_same, heisenbergEvolution_single, Matrix.single_mul_single_same,
    hexp, mul_one, one_mul, ← smul_eq_mul, ← Matrix.smul_single, map_smul, smul_eq_mul] at h'

/-- In a KMS state of the Heisenberg dynamics, the transition operator `|i⟩⟨j|` between the energy
eigenstates of two different microstates `i` and `j` has expectation value zero. -/
lemma extend_single_eq_zero_of_isKMSState (h : 𝓒.heisenbergDynamics.IsKMSState β ω) {i j : ι}
    (hij : i ≠ j) : ω.extend (Matrix.single i j 1) = 0 :=
  𝓒.apply_single_eq_zero_of_mul_eq (φ := ω.extend.toLinearMap)
    (𝓒.extend_mul_eq_extend_mul_heisenbergEvolution h) hij

/-- In a KMS state at inverse temperature `β` of the Heisenberg dynamics, the occupation of the
energy eigenstate of the microstate `i` is `e^{-β(E_i - E_j)}` times that of the microstate `j`,
where `E_i` and `E_j` are the energies of these microstates. -/
lemma extend_single_self_eq_of_isKMSState (h : 𝓒.heisenbergDynamics.IsKMSState β ω) (i j : ι) :
    ω.extend (Matrix.single i i 1) =
      exp (-(β * (𝓒.energy i - 𝓒.energy j))) * ω.extend (Matrix.single j j 1) :=
  𝓒.apply_single_self_eq_of_mul_eq (φ := ω.extend.toLinearMap)
    (𝓒.extend_mul_eq_extend_mul_heisenbergEvolution h) i j

/-- On the full matrix algebra of a finite system, a linear functional satisfying the
imaginary-time KMS identity is proportional to the
thermal expectation at the same inverse temperature. -/
lemma apply_eq_mul_extend_of_mul_eq (h : 𝓒.heisenbergDynamics.IsKMSState β ω)
    (hφ : ∀ A B, φ (B * A) = φ (A * 𝓒.heisenbergEvolution (I * ℏ * β) B)) (A : Matrix ι ι ℂ) :
    φ A = φ 1 * ω.extend A := by
  have hdiag (i : ι) : φ (Matrix.single i i 1) = φ 1 * ω.extend (Matrix.single i i 1) := by
    calc φ (Matrix.single i i 1)
        = φ (Matrix.single i i 1) * ∑ j, ω.extend (Matrix.single j j 1) := by
          rw [← map_sum, Matrix.sum_single_one, State.extend_one, mul_one]
      _ = ∑ j, φ (Matrix.single j j 1) * ω.extend (Matrix.single i i 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [𝓒.apply_single_self_eq_of_mul_eq hφ i j,
            𝓒.extend_single_self_eq_of_isKMSState h i j]
          ring
      _ = φ 1 * ω.extend (Matrix.single i i 1) := by
          rw [← Finset.sum_mul, ← map_sum, Matrix.sum_single_one]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_one (A i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul, map_smul]
  obtain rfl | hij := eq_or_ne i j
  · rw [hdiag, mul_smul_comm]
  · rw [𝓒.apply_single_eq_zero_of_mul_eq hφ hij,
      𝓒.extend_single_eq_zero_of_isKMSState h hij, smul_zero, mul_zero]

/-- The Heisenberg dynamics of a finite ensemble has at most one KMS state at each inverse
temperature `β`. -/
lemma eq_of_isKMSState (h : 𝓒.heisenbergDynamics.IsKMSState β ω)
    (h' : 𝓒.heisenbergDynamics.IsKMSState β ω') : ω = ω' := by
  have hext : ω.extend = ω'.extend := by
    ext A
    simpa only [PositiveLinearMap.coe_toLinearMap, State.extend_one, one_mul] using
      𝓒.apply_eq_mul_extend_of_mul_eq (φ := ω.extend.toLinearMap) h'
        (𝓒.extend_mul_eq_extend_mul_heisenbergEvolution h) A
  exact (State.complexEquiv _).injective (Subtype.ext hext)

/-! ## C. Equilibrium of two independent systems -/

open scoped Kronecker

variable {ι1 : Type} [Fintype ι1] [DecidableEq ι1] [MeasurableSpace ι1]
  (𝓒1 : CanonicalEnsemble ι1) {ρ : (ofCStarAlgebra (Matrix (ι × ι1) (ι × ι1) ℂ)).State}

/-- Restricting a joint KMS state to the first of two independent systems preserves the KMS
condition at the same inverse temperature. -/
lemma isKMSState_comap_kroneckerOneStarAlgHom
    (h : (𝓒 + 𝓒1).heisenbergDynamics.IsKMSState β ρ) :
    𝓒.heisenbergDynamics.IsKMSState β
      (ρ.comap (Channel.ofStarAlgHom (Matrix.kroneckerOneStarAlgHom ι1))) :=
  h.comap _ (𝓒.kroneckerOneStarAlgHom_heisenbergDynamics 𝓒1)

/-- Restricting a joint KMS state to the second of two independent systems preserves the KMS
condition at the same inverse temperature. -/
lemma isKMSState_comap_oneKroneckerStarAlgHom
    (h : (𝓒 + 𝓒1).heisenbergDynamics.IsKMSState β ρ) :
    𝓒1.heisenbergDynamics.IsKMSState β
      (ρ.comap (Channel.ofStarAlgHom (Matrix.oneKroneckerStarAlgHom ι))) :=
  h.comap _ (𝓒.oneKroneckerStarAlgHom_heisenbergDynamics 𝓒1)

/-- In a joint KMS state of two independent finite systems, joint expectations factor into
expectations on the individual systems. -/
lemma extend_kronecker_eq_mul_of_isKMSState
    (h : (𝓒 + 𝓒1).heisenbergDynamics.IsKMSState β ρ)
    (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ) :
    ρ.extend (A ⊗ₖ B) = ρ.extend (A ⊗ₖ (1 : Matrix ι1 ι1 ℂ)) *
      ρ.extend ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
  let φ : Matrix ι1 ι1 ℂ →ₗ[ℂ] ℂ := ρ.extend.toLinearMap.comp (Matrix.kroneckerBilinear A)
  have hφ (X Y : Matrix ι1 ι1 ℂ) :
      φ (Y * X) = φ (X * 𝓒1.heisenbergEvolution (I * ℏ * β) Y) := by
    have he := (𝓒 + 𝓒1).extend_mul_eq_extend_mul_heisenbergEvolution h (A ⊗ₖ X)
      ((1 : Matrix ι ι ℂ) ⊗ₖ Y)
    rw [heisenbergEvolution_kronecker, map_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one] at he
    exact he
  have he := 𝓒1.apply_eq_mul_extend_of_mul_eq
    (𝓒.isKMSState_comap_oneKroneckerStarAlgHom 𝓒1 h) hφ B
  simp only [State.extend_comap, PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap,
    Channel.extend_ofStarAlgHom_apply] at he
  exact he

/-- A product state of two independent systems in equilibrium at the same inverse temperature
is a KMS state for the joint dynamics. -/
lemma isKMSState_add_of_extend_kronecker
    {ω1 : (ofCStarAlgebra (Matrix ι1 ι1 ℂ)).State}
    (h : 𝓒.heisenbergDynamics.IsKMSState β ω) (h1 : 𝓒1.heisenbergDynamics.IsKMSState β ω1)
    (hρ : ∀ A B, ρ.extend (A ⊗ₖ B) = ω.extend A * ω1.extend B) :
    (𝓒 + 𝓒1).heisenbergDynamics.IsKMSState β ρ := by
  rw [isKMSState_iff_extend_mul_eq_extend_mul_heisenbergEvolution]
  intro X Y
  induction X using Matrix.kronecker_induction_on with
  | hadd X X' hX hX' => rw [mul_add, add_mul, map_add, map_add, hX, hX']
  | hk A B =>
    induction Y using Matrix.kronecker_induction_on with
    | hadd Y Y' hY hY' => rw [add_mul, map_add, map_add, mul_add, map_add, hY, hY']
    | hk C D =>
      rw [heisenbergEvolution_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hρ, hρ, 𝓒.extend_mul_eq_extend_mul_heisenbergEvolution h,
        𝓒1.extend_mul_eq_extend_mul_heisenbergEvolution h1]

/-- Two independent finite systems are jointly in thermal equilibrium exactly when their
marginals are KMS states at the prescribed inverse temperature and joint expectations factor. -/
lemma isKMSState_add_iff :
    (𝓒 + 𝓒1).heisenbergDynamics.IsKMSState β ρ ↔
      𝓒.heisenbergDynamics.IsKMSState β
        (ρ.comap (Channel.ofStarAlgHom (Matrix.kroneckerOneStarAlgHom ι1))) ∧
      𝓒1.heisenbergDynamics.IsKMSState β
        (ρ.comap (Channel.ofStarAlgHom (Matrix.oneKroneckerStarAlgHom ι))) ∧
      ∀ (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ),
        ρ.extend (A ⊗ₖ B) = ρ.extend (A ⊗ₖ (1 : Matrix ι1 ι1 ℂ)) *
          ρ.extend ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
  refine ⟨fun h => ⟨𝓒.isKMSState_comap_kroneckerOneStarAlgHom 𝓒1 h,
    𝓒.isKMSState_comap_oneKroneckerStarAlgHom 𝓒1 h,
    𝓒.extend_kronecker_eq_mul_of_isKMSState 𝓒1 h⟩, ?_⟩
  rintro ⟨h, h1, hρ⟩
  apply 𝓒.isKMSState_add_of_extend_kronecker 𝓒1 h h1
  intro A B
  simpa only [State.extend_comap, PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap,
    Channel.extend_ofStarAlgHom_apply,
    Matrix.kroneckerOneStarAlgHom_apply, Matrix.oneKroneckerStarAlgHom_apply] using hρ A B

/-! ## D. Independent copies -/

open Matrix

variable {n : ℕ}

variable {σ : (ofCStarAlgebra (Matrix (Fin n → ι) (Fin n → ι) ℂ)).State}

/-- Every single-copy marginal of a KMS state of independent copies satisfies the KMS
condition at the same inverse temperature. -/
lemma isKMSState_comap_kroneckerPiStarAlgHom
    (h : (nsmul n 𝓒).heisenbergDynamics.IsKMSState β σ) (k : Fin n) :
    𝓒.heisenbergDynamics.IsKMSState β
      (σ.comap (Channel.ofStarAlgHom (kroneckerPiStarAlgHom k))) :=
  h.comap _ (𝓒.kroneckerPiStarAlgHom_heisenbergDynamics k)

end CanonicalEnsemble
