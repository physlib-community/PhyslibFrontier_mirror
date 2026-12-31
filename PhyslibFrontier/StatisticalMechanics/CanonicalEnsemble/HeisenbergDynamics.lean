/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.Kronecker
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.EntireAnalytic
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HeisenbergEvolution

/-!
# Heisenberg dynamics of a finite canonical ensemble

## i. Overview

The observables of a canonical ensemble with finitely many microstates are the self-adjoint
matrices in an energy eigenbasis, and all matrices form a C⋆-algebra. At a real time `t` the
Heisenberg evolution is `A ↦ e^{itH/ℏ} A e^{-itH/ℏ}`, where `H` is the Hamiltonian matrix. It
respects sums, products and adjoints. It obeys the group law, and every matrix moves continuously
in time. So it makes the matrix algebra a C⋆-dynamical system, the Heisenberg dynamics of the
ensemble. This puts the finite ensemble in the general setting of C⋆-dynamical systems, where
thermal equilibrium is given by the KMS condition.

The Heisenberg evolution is defined at every complex time, and an observable evolved for the
complex time `z` is an analytic function of `z`. So every observable of a finite ensemble is
entire analytic for the Heisenberg dynamics.

The Heisenberg dynamics of two independent systems evolves each system on its own.

## ii. Key results

* `CanonicalEnsemble.heisenbergDynamics` is the Heisenberg evolution at real times as a
  C⋆-dynamical system.
* `CanonicalEnsemble.isEntireAnalytic_heisenbergDynamics` says that every observable is entire
  analytic for the Heisenberg dynamics.
* `CanonicalEnsemble.heisenbergDynamics_kronecker` says that two independent systems evolve
  independently.

## iii. Table of contents

- A. The Heisenberg dynamics
- B. Evolution in complex time
- C. Two independent systems
- D. Independent copies

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [Chapter 2, Definition 2.7.1](https://doi.org/10.1007/978-3-662-02520-8_2).
  [ref: bratteli_robinson_1]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.5.3, Definition 2.5.20](https://doi.org/10.1007/978-3-662-02520-8_2)
  (entire analytic elements).
  [ref: bratteli_robinson_1]
-/

@[expose] public section

namespace CanonicalEnsemble

open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)

/-! ## A. The Heisenberg dynamics -/

/-- The Heisenberg evolution at real times, as a C⋆-dynamical system on the algebra of
observables. -/
noncomputable def heisenbergDynamics : CStarDynamicalSystem (Matrix ι ι ℂ) where
  evolution t :=
    { 𝓒.heisenbergEvolution t with
      map_smul' := map_smul (𝓒.heisenbergEvolution t)
      map_star' A := (𝓒.conjTranspose_heisenbergEvolution_ofReal t A).symm }
  evolution_zero' := 𝓒.heisenbergEvolution_zero
  evolution_add' s t A := by
    simpa using 𝓒.heisenbergEvolution_add s t A
  continuous_evolution' := 𝓒.continuous_heisenbergEvolution_ofReal

/-- The Heisenberg dynamics evolves an observable over the real time `t` by the Heisenberg
evolution. -/
@[simp] lemma heisenbergDynamics_apply (t : ℝ) (A : Matrix ι ι ℂ) :
    𝓒.heisenbergDynamics t A = 𝓒.heisenbergEvolution t A := rfl

/-! ## B. Evolution in complex time -/

/-- Every observable is entire analytic for the Heisenberg dynamics. Its evolution extends to
complex times by the Heisenberg evolution. -/
lemma isEntireAnalytic_heisenbergDynamics (A : Matrix ι ι ℂ) :
    𝓒.heisenbergDynamics.IsEntireAnalytic A :=
  ⟨fun z => 𝓒.heisenbergEvolution z A, 𝓒.differentiable_heisenbergEvolution A, fun _ => rfl⟩

/-! ## C. Two independent systems -/

open scoped Kronecker

variable {ι1 : Type} [Fintype ι1] [DecidableEq ι1] [MeasurableSpace ι1]
  (𝓒1 : CanonicalEnsemble ι1)

/-- Under the Heisenberg dynamics of two independent systems, the Kronecker product `A ⊗ₖ B` of an
operator `A` of the first system and `B` of the second evolves to the Kronecker product of the
evolved operators. -/
lemma heisenbergDynamics_kronecker (t : ℝ) (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ) :
    (𝓒 + 𝓒1).heisenbergDynamics t (A ⊗ₖ B) =
      𝓒.heisenbergDynamics t A ⊗ₖ 𝓒1.heisenbergDynamics t B :=
  𝓒.heisenbergEvolution_kronecker 𝓒1 t A B

/-- An observable of the first of two independent systems evolves under the joint
Heisenberg dynamics just as it does in isolation. -/
lemma kroneckerOneStarAlgHom_heisenbergDynamics (t : ℝ) (A : Matrix ι ι ℂ) :
    Matrix.kroneckerOneStarAlgHom ι1 (𝓒.heisenbergDynamics t A) =
      (𝓒 + 𝓒1).heisenbergDynamics t (Matrix.kroneckerOneStarAlgHom ι1 A) := by
  rw [Matrix.kroneckerOneStarAlgHom_apply, Matrix.kroneckerOneStarAlgHom_apply,
    heisenbergDynamics_kronecker, map_one]

/-- An observable of the second of two independent systems evolves under the joint
Heisenberg dynamics just as it does in isolation. -/
lemma oneKroneckerStarAlgHom_heisenbergDynamics (t : ℝ) (B : Matrix ι1 ι1 ℂ) :
    Matrix.oneKroneckerStarAlgHom ι (𝓒1.heisenbergDynamics t B) =
      (𝓒 + 𝓒1).heisenbergDynamics t (Matrix.oneKroneckerStarAlgHom ι B) := by
  rw [Matrix.oneKroneckerStarAlgHom_apply, Matrix.oneKroneckerStarAlgHom_apply,
    heisenbergDynamics_kronecker, map_one]

/-! ## D. Independent copies -/

open Matrix

variable {n : ℕ}

/-- The real time dynamics of independent copies acts separately on each factor. -/
lemma heisenbergDynamics_kroneckerPi (t : ℝ) (A : Fin n → Matrix ι ι ℂ) :
    (nsmul n 𝓒).heisenbergDynamics t (kroneckerPi A) =
      kroneckerPi (fun k => 𝓒.heisenbergDynamics t (A k)) :=
  𝓒.heisenbergEvolution_kroneckerPi t A

/-- For independent copies, embedding an operator on one copy commutes with the
Heisenberg dynamics. -/
lemma kroneckerPiStarAlgHom_heisenbergDynamics (k : Fin n) (t : ℝ) (A : Matrix ι ι ℂ) :
    kroneckerPiStarAlgHom k (𝓒.heisenbergDynamics t A) =
      (nsmul n 𝓒).heisenbergDynamics t (kroneckerPiStarAlgHom k A) := by
  rw [kroneckerPiStarAlgHom_apply, kroneckerPiStarAlgHom_apply, heisenbergDynamics_kroneckerPi]
  congr 1
  funext l
  split <;> simp

end CanonicalEnsemble
