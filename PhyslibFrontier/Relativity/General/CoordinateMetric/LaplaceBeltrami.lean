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

On a product of two fields the operator obeys a Leibniz rule,
`□(φψ) = (□φ) ψ + φ (□ψ) + g^ab (∂_a φ ∂_b ψ + ∂_b φ ∂_a ψ)`. The last term contracts the
gradients of the two fields with the inverse metric.

The chart is `ι → ℝ` for a finite set `ι` of coordinate labels. The metric and its inverse are a
`GeneralRelativity.CoordinateMetric`.

## ii. Key results

- `GeneralRelativity.laplaceBeltrami` : the Laplace–Beltrami operator of a coordinate metric.
- `GeneralRelativity.laplaceBeltrami_const` : the Laplace–Beltrami operator annihilates a constant
  field.
- `GeneralRelativity.laplaceBeltrami_of_diagonal` : the Laplace–Beltrami operator when the inverse
  metric is diagonal.
- `GeneralRelativity.laplaceBeltrami_mul` : the Leibniz rule for a product of two fields.

## iii. Table of contents

- A. The Laplace–Beltrami operator
- B. The Leibniz rule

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

/-- The Laplace–Beltrami operator of a coordinate metric on a scalar field at a point depends only
on the values of the field near the point. -/
lemma laplaceBeltrami_congr (g : CoordinateMetric ι) {φ ψ : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (h : φ =ᶠ[nhds p] ψ) : laplaceBeltrami g φ p = laplaceBeltrami g ψ p := by
  have h2 (b : ι) : partialDerivative b φ =ᶠ[nhds p] partialDerivative b ψ :=
    h.eventuallyEq_nhds.mono fun q hq => partialDerivative_congr hq b
  simp only [laplaceBeltrami, fun a b => partialDerivative_congr (h2 b) a,
    fun c => partialDerivative_congr h c]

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

/-!

## B. The Leibniz rule

-/

/-- The Leibniz rule for the Laplace–Beltrami operator of a coordinate metric on a product of two
scalar fields, with a cross term that contracts the gradients of the two fields with the inverse
metric. -/
lemma laplaceBeltrami_mul (g : CoordinateMetric ι) {φ ψ : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    laplaceBeltrami g (fun q => φ q * ψ q) p =
      laplaceBeltrami g φ p * ψ p + φ p * laplaceBeltrami g ψ p +
        ∑ a, ∑ b, g.inverse p a b * (partialDerivative a φ p * partialDerivative b ψ p +
          partialDerivative b φ p * partialDerivative a ψ p) := by
  have hφ1 : DifferentiableAt ℝ φ p := hφ.differentiableAt (by norm_num)
  have hψ1 : DifferentiableAt ℝ ψ p := hψ.differentiableAt (by norm_num)
  have hc (a b : ι) : ∑ c, christoffel g p c a b *
      (partialDerivative c φ p * ψ p + φ p * partialDerivative c ψ p) =
      (∑ c, christoffel g p c a b * partialDerivative c φ p) * ψ p +
        φ p * ∑ c, christoffel g p c a b * partialDerivative c ψ p := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [laplaceBeltrami, partialDerivative_partialDerivative_mul hφ hψ,
    partialDerivative_mul hφ1 hψ1, hc]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

end GeneralRelativity
