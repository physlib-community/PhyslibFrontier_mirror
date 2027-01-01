/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.Basic
/-!

# The massless scalar box integral in four Euclidean dimensions

## i. Overview

The massless scalar box integral with four external points is the integral over
four-dimensional Euclidean space of the product of the inverse squared distances to
those points. In momentum space the points are the dual coordinates of the external
momenta. The normalisation is `d⁴X` with no factors of `π`.

## ii. Key results

- `FeynmanParametrisation.masslessBoxIntegral` is the box integral.
- `FeynmanParametrisation.masslessBoxIntegral_eq_toReal_lintegral` writes it through the
  lower Lebesgue integral of its nonnegative integrand.

## iii. Table of contents

- A. The box integral

## iv. References

* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 4.1.1, the
  `Δ = 1` case of equation (4.1). <https://ar5iv.labs.arxiv.org/html/2201.09626#S4.SS1>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace FeynmanParametrisation

/-!

## A. The box integral

-/

/-- The integrand of the massless scalar box integral in four Euclidean dimensions, the product of
the four massless propagators joining the integration point `X` to the box's external points
`p i`. At an external point Lean returns zero. -/
def masslessBoxIntegrand (p : Fin 4 → Space 4) (X : Space 4) : ℝ :=
  ∏ i, scalarPropagator (‖X - p i‖ ^ 2)

/-- The massless scalar box integral with four external points in four Euclidean dimensions.
If the integral diverges Lean returns zero, not a physical value. -/
def masslessBoxIntegral (p : Fin 4 → Space 4) : ℝ :=
  ∫ X, masslessBoxIntegrand p X

variable {p : Fin 4 → Space 4}

lemma masslessBoxIntegrand_eq_prod_inv (p : Fin 4 → Space 4) (X : Space 4) :
    masslessBoxIntegrand p X = ∏ i, (‖X - p i‖ ^ 2)⁻¹ := by
  simp only [masslessBoxIntegrand, scalarPropagator_eq_inv]

lemma masslessBoxIntegrand_nonneg (p : Fin 4 → Space 4) (X : Space 4) :
    0 ≤ masslessBoxIntegrand p X := by
  rw [masslessBoxIntegrand_eq_prod_inv]
  positivity

@[fun_prop]
lemma measurable_masslessBoxIntegrand (p : Fin 4 → Space 4) :
    Measurable (masslessBoxIntegrand p) := by
  rw [funext (masslessBoxIntegrand_eq_prod_inv p)]
  fun_prop

/-- The massless box integrand is unchanged by a linear isometry of four-dimensional Euclidean
space that fixes all four external points. -/
lemma masslessBoxIntegrand_linearIsometryEquiv_apply (e : Space 4 ≃ₗᵢ[ℝ] Space 4)
    (he : ∀ i, e (p i) = p i) (X : Space 4) :
    masslessBoxIntegrand p (e X) = masslessBoxIntegrand p X := by
  simp only [masslessBoxIntegrand_eq_prod_inv]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_lhs => rw [← he i]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma masslessBoxIntegral_eq_toReal_lintegral (p : Fin 4 → Space 4) :
    masslessBoxIntegral p = (∫⁻ X, ENNReal.ofReal (masslessBoxIntegrand p X)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (masslessBoxIntegrand_nonneg p))
    (measurable_masslessBoxIntegrand p).aestronglyMeasurable

end FeynmanParametrisation
