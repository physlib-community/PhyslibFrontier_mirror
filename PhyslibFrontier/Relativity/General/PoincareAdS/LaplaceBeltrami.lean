/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.Christoffel
public import PhyslibFrontier.Relativity.General.CoordinateMetric.LaplaceBeltrami
/-!

# The Laplace–Beltrami operator of anti-de Sitter space

## i. Overview

The Laplace–Beltrami operator `□` is the wave operator of a scalar field `φ` in curved spacetime.
It appears in the Klein–Gordon equation `(□ - m²) φ = 0` of a field of mass `m`.

In anti-de Sitter space in Poincaré coordinates it is
`□φ = (z²/L²) (η^ab ∂_a ∂_b φ - (d-1)/z ∂_z φ)`. Here `z` is the Poincaré coordinate, `L` is the
anti-de Sitter radius, `η^ab` is the flat metric and `d` is the number of coordinates along the
boundary. The first term is the flat wave operator, rescaled. The second term comes from the
curvature.

For a field that depends only on `z` the operator reduces to an ordinary differential operator in
`z`. This is the case that fixes how a field falls off towards the boundary.

On a product of two fields the operator obeys a Leibniz rule,
`□(φψ) = (□φ) ψ + φ (□ψ) + 2 (z²/L²) η^ab ∂_a φ ∂_b ψ`.

## ii. Key results

- `PoincareAdS.laplaceBeltrami` : the Laplace–Beltrami operator of the anti-de Sitter metric.
- `PoincareAdS.laplaceBeltrami_eq` : its value in Poincaré coordinates.
- `PoincareAdS.laplaceBeltrami_of_hasDerivAt` : its value on a field that depends only on the
  Poincaré coordinate.
- `PoincareAdS.laplaceBeltrami_mul` : the Leibniz rule for a product of two fields.

## iii. Table of contents

- A. The Laplace–Beltrami operator
- B. Its value in Poincaré coordinates
- C. Fields that depend only on the Poincaré coordinate
- D. The Leibniz rule

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 4.1, equations
  (4.34) and (4.35), the wave operator of anti-de Sitter space in Poincaré coordinates,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S4.SS1>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

open scoped Topology

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The Laplace–Beltrami operator

-/

/-- The Laplace–Beltrami operator `□φ = g^ab (∂_a ∂_b φ - Γ^c_ab ∂_c φ)` of the anti-de Sitter
metric, acting on the scalar field `φ` at the point `p`. -/
noncomputable def laplaceBeltrami (φ : (Option ι → ℝ) → ℝ) (p : Option ι → ℝ) : ℝ :=
  GeneralRelativity.laplaceBeltrami A.coordinateMetric φ p

lemma laplaceBeltrami_eq_sum (φ : (Option ι → ℝ) → ℝ) (p : Option ι → ℝ) :
    A.laplaceBeltrami φ p = ∑ a, A.inverseMetric p a a *
      (partialDerivative a (partialDerivative a φ) p -
        ∑ c, A.christoffel p c a a * partialDerivative c φ p) :=
  GeneralRelativity.laplaceBeltrami_of_diagonal (fun _ _ h => A.inverseMetric_of_ne p h) φ

/-- The Laplace–Beltrami operator of anti-de Sitter space on a scalar field at a point depends
only on the values of the field near the point. -/
lemma laplaceBeltrami_congr {φ ψ : (Option ι → ℝ) → ℝ} {p : Option ι → ℝ} (h : φ =ᶠ[𝓝 p] ψ) :
    A.laplaceBeltrami φ p = A.laplaceBeltrami ψ p :=
  GeneralRelativity.laplaceBeltrami_congr A.coordinateMetric h

/-!

## B. Its value in Poincaré coordinates

-/

/-- The Laplace–Beltrami operator of anti-de Sitter space is the flat wave operator plus a first
derivative along the Poincaré coordinate, rescaled by the inverse of the conformal factor of the
metric. -/
lemma laplaceBeltrami_eq {p : Option ι → ℝ} (hp : 0 < p none) (φ : (Option ι → ℝ) → ℝ) :
    A.laplaceBeltrami φ p = p none ^ 2 / A.radius ^ 2 *
      (∑ a, A.flatMetricSign a * partialDerivative a (partialDerivative a φ) p -
        (Fintype.card ι - 1) / p none * partialDerivative none φ p) := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  have hz : p none ≠ 0 := hp.ne'
  have hterm (a : Option ι) : A.inverseMetric p a a *
      (partialDerivative a (partialDerivative a φ) p -
        ∑ c, A.christoffel p c a a * partialDerivative c φ p) =
      p none ^ 2 / A.radius ^ 2 *
        (A.flatMetricSign a * partialDerivative a (partialDerivative a φ) p) +
      p none / A.radius ^ 2 * partialDerivative none φ p * (if a = none then 1 else -1) := by
    rcases a with _ | α
    · simp [christoffel_eq A hp, Fintype.sum_option]
      field_simp
    · have hσ := A.signature_mul_self α
      simp [christoffel_eq A hp, Fintype.sum_option]
      field_simp
      linear_combination -(partialDerivative none φ p) * hσ
  simp only [laplaceBeltrami_eq_sum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Fintype.sum_option]
  field_simp
  ring

/-!

## C. Fields that depend only on the Poincaré coordinate

-/

/-- On a scalar field that depends only on the Poincaré coordinate, the Laplace–Beltrami operator
of anti-de Sitter space acts as an ordinary differential operator in that coordinate. -/
lemma laplaceBeltrami_of_hasDerivAt {p : Option ι → ℝ} (hp : 0 < p none) {f f' : ℝ → ℝ}
    {f'' : ℝ} (hf : ∀ᶠ y in 𝓝 (p none), HasDerivAt f (f' y) y)
    (hf' : HasDerivAt f' f'' (p none)) :
    A.laplaceBeltrami (fun q => f (q none)) p =
      p none ^ 2 / A.radius ^ 2 * (f'' - (Fintype.card ι - 1) / p none * f' (p none)) := by
  have h1 : ∀ᶠ q : Option ι → ℝ in 𝓝 p, ∀ a,
      partialDerivative a (fun q => f (q none)) q = if a = none then f' (q none) else 0 := by
    filter_upwards [(continuous_apply none).continuousAt.eventually hf] with q hq a
    exact partialDerivative_of_hasDerivAt hq a
  have h2 (a : Option ι) : partialDerivative a (partialDerivative a (fun q => f (q none))) p =
      if a = none then f'' else 0 := by
    rcases a with _ | α
    · rw [partialDerivative_congr (g := fun q => f' (q none))
        (h1.mono fun q hq => by simpa using hq none)]
      simpa using partialDerivative_of_hasDerivAt hf' none
    · rw [partialDerivative_congr (g := fun _ => 0)
        (h1.mono fun q hq => by simpa using hq (some α))]
      simp
  rw [A.laplaceBeltrami_eq hp, h1.self_of_nhds none]
  simp [h2]

/-!

## D. The Leibniz rule

-/

/-- The Leibniz rule for the Laplace–Beltrami operator of anti-de Sitter space on a product of two
scalar fields, with a cross term that contracts the gradients of the two fields with the inverse
metric. -/
lemma laplaceBeltrami_mul {φ ψ : (Option ι → ℝ) → ℝ} {p : Option ι → ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    A.laplaceBeltrami (fun q => φ q * ψ q) p =
      A.laplaceBeltrami φ p * ψ p + φ p * A.laplaceBeltrami ψ p +
        2 * (p none ^ 2 / A.radius ^ 2) *
          ∑ a, A.flatMetricSign a * (partialDerivative a φ p * partialDerivative a ψ p) := by
  simp only [laplaceBeltrami, GeneralRelativity.laplaceBeltrami_mul A.coordinateMetric hφ hψ,
    coordinateMetric_inverse]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [A.inverseMetric_of_ne p hb.symm, zero_mul])
    (by simp), inverseMetric_self]
  ring

end PoincareAdS

end GeneralRelativity
