/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Fintype.List
public import PhyslibFrontier.QuantumMechanics.CARSystem.MajoranaMonomial
/-!

# Finitely many Majorana modes have a finite-dimensional algebra

## i. Overview

For orthonormal labels `e_i`, the polynomials in the fields `B(e_i)` of a system of canonical
anticommutation relations (CAR) are the observables of the Majorana modes `i`. Every such
polynomial is a superposition of products in which no Majorana mode is repeated. Finitely many
Majorana modes have only finitely many such products, so their algebra of observables is
finite-dimensional.

## ii. Key results

- `CARSystem.finiteDimensional_adjoin` : the fields of finitely many Majorana modes
  generate a finite-dimensional algebra.

## iii. Table of contents

- A. The algebra of finitely many Majorana modes

## iv. References

* Wikipedia contributors, Clifford algebra, section Basis and dimension (the products of distinct
  orthogonal basis vectors span the algebra),
  <https://en.wikipedia.org/wiki/Clifford_algebra#Basis_and_dimension>.
  [ref: wikipedia_clifford_algebra]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

variable {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Ring A] [StarRing A]
  [Algebra ℂ A] (B : CARSystem (innerₗ E) A) {e : ι → E} (he : Orthonormal ℝ e)

/-!

## A. The algebra of finitely many Majorana modes

-/

include he in
/-- The fields of finitely many Majorana modes generate a finite-dimensional algebra. -/
lemma finiteDimensional_adjoin [Finite ι] :
    FiniteDimensional ℂ (Algebra.adjoin ℂ (Set.range fun i => B (e i))) := by
  classical
  have := Fintype.ofFinite ι
  have hfin : (B.majoranaMonomial e '' {v | v.Nodup}).Finite :=
    Set.Finite.image _ (Set.finite_coe_iff.1 (inferInstanceAs (Finite {v : List ι // v.Nodup})))
  have := FiniteDimensional.span_of_finite ℂ hfin
  have hle : (Algebra.adjoin ℂ (Set.range fun i => B (e i))).toSubmodule ≤
      Submodule.span ℂ (B.majoranaMonomial e '' {v | v.Nodup}) := by
    rw [toSubmodule_adjoin_eq_span_majoranaMonomial, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, c, hv, -, h⟩ := B.exists_nodup_majoranaMonomial_eq he w
    exact h ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨v, hv, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

end QuantumMechanics.CARSystem
