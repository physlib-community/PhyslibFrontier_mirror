/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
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

## ii. Key results

* `CanonicalEnsemble.heisenbergDynamics` is the Heisenberg evolution at real times as a
  C⋆-dynamical system.
* `CanonicalEnsemble.isEntireAnalytic_heisenbergDynamics` says that every observable is entire
  analytic for the Heisenberg dynamics.

## iii. Table of contents

- A. The Heisenberg dynamics
- B. Evolution in complex time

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

end CanonicalEnsemble
