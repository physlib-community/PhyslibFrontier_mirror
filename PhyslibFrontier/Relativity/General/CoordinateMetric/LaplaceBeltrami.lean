/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.Christoffel
/-!

# The Laplace–Beltrami operator of a coordinate metric

## i. Overview

The Laplace–Beltrami operator `□` is the wave operator of a scalar field `φ` in curved spacetime.
It replaces the d'Alembertian of flat spacetime in the field equation of a scalar field. It is
the covariant divergence of the gradient of the field, `□φ = g^ab (∂_a ∂_b φ - Γ^c_ab ∂_c φ)`.
Here `g^ab` is the inverse metric and `Γ^c_ab` are the Christoffel symbols.

The chart is `ι → ℝ` for a finite set `ι` of coordinate labels. The metric and its inverse are a
`GeneralRelativity.CoordinateMetric`.

## ii. Key results

- `GeneralRelativity.laplaceBeltrami` : the Laplace–Beltrami operator of a coordinate metric.
- `GeneralRelativity.laplaceBeltrami_const` : the Laplace–Beltrami operator annihilates a constant
  field.
- `GeneralRelativity.laplaceBeltrami_of_diagonal` : the Laplace–Beltrami operator when the inverse
  metric is diagonal.

## iii. Table of contents

- A. The Laplace–Beltrami operator

## iv. References

* Wikipedia, Laplace–Beltrami operator, section Tensor Laplacian, the trace of the Hessian of a
  scalar field.
  <https://en.wikipedia.org/wiki/Laplace%E2%80%93Beltrami_operator#Tensor_Laplacian>.
  [ref: wikipedia_laplace_beltrami_operator]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The Laplace–Beltrami operator

-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Laplace–Beltrami operator `□φ = g^ab (∂_a ∂_b φ - Γ^c_ab ∂_c φ)` of a coordinate metric
with inverse components `g^ab` and Christoffel symbols `Γ^c_ab`, acting on the scalar field `φ` at
the point `p` of the chart. -/
noncomputable def laplaceBeltrami (g : CoordinateMetric ι) (φ : (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, g.inverse p a b *
    (partialDerivative a (partialDerivative b φ) p -
      ∑ c, christoffel g p c a b * partialDerivative c φ p)

/-- The Laplace–Beltrami operator of a coordinate metric annihilates a constant scalar field. -/
@[simp]
lemma laplaceBeltrami_const (g : CoordinateMetric ι) (k : ℝ) (p : ι → ℝ) :
    laplaceBeltrami g (fun _ => k) p = 0 := by
  have h (b : ι) : partialDerivative b (fun _ : ι → ℝ => k) = fun _ => 0 :=
    funext (partialDerivative_const b k)
  simp [laplaceBeltrami, h]

/-- When the inverse metric is diagonal at a point, the Laplace–Beltrami operator there contains no
mixed second derivatives of the scalar field. -/
lemma laplaceBeltrami_of_diagonal {g : CoordinateMetric ι} {p : ι → ℝ}
    (h : ∀ a b, a ≠ b → g.inverse p a b = 0) (φ : (ι → ℝ) → ℝ) :
    laplaceBeltrami g φ p = ∑ a, g.inverse p a a *
      (partialDerivative a (partialDerivative a φ) p -
        ∑ c, christoffel g p c a a * partialDerivative c φ p) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    rw [h a b hb.symm, zero_mul]
  · simp

end GeneralRelativity
