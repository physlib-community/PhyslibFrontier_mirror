/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.CombinedDenominator.Basic
/-!

# The Feynman parameter simplex

## i. Overview

We use one parameter in the unit interval for each additional propagator. The parameter
rescales all previous weights, leaving the rest of the unit weight for the new propagator.
This gives nested interval integrals without a delta function constraint.

## ii. Key results

- `FeynmanParametrisation.scalarPropagator_mul_prod_eq_combinedDenominatorSimplexAverage`
  combines a nonempty list of scalar propagators with positive denominators.

## iii. Table of contents

- A. Integration over Feynman parameters

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.3, equation (2.171).
  <https://arxiv.org/pdf/2201.03593#page=47>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

namespace FeynmanParametrisation

/-!

## A. Integration over Feynman parameters

The first denominator `A` anchors the simplex. Each entry of the list contributes one
more parameter. For the list `B :: Bs`, first form the combined
denominator of `A` and `Bs`. Multiply its weights by `x` and give `B` weight `1 - x`.
The `Bs.length` independent old weights contribute the Jacobian `x ^ Bs.length`.
The factor `Bs.length + 1` normalises the new integration, so the full factorial is
included in the measure.

-/

/-- The normalised simplex average of `f` evaluated on a weighted sum of propagator
denominators. The simplex coordinates are nonnegative weights summing to one, one for
the first denominator `A` and one for each entry of the remaining list `Bs`. -/
def combinedDenominatorSimplexAverage (A : ℝ) : List ℝ → (ℝ → ℝ) → ℝ
  | [], f => f A
  | B :: Bs, f => combinedDenominatorSimplexAverage A Bs fun D =>
        (Bs.length + 1 : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ Bs.length * f (combinedDenominator D B x)

variable {A : ℝ} {Bs : List ℝ} {f g : ℝ → ℝ}

@[simp]
lemma combinedDenominatorSimplexAverage_nil (A : ℝ) (f : ℝ → ℝ) :
    combinedDenominatorSimplexAverage A [] f = f A := rfl

lemma combinedDenominatorSimplexAverage_cons (A B : ℝ) (Bs : List ℝ) (f : ℝ → ℝ) :
    combinedDenominatorSimplexAverage A (B :: Bs) f =
      combinedDenominatorSimplexAverage A Bs fun D =>
        (Bs.length + 1 : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ Bs.length * f (combinedDenominator D B x) := rfl

/-- For positive input denominators, integrands that agree on all positive combined
denominators give the same simplex integral. -/
lemma combinedDenominatorSimplexAverage_congr (hA : 0 < A) (hBs : ∀ B ∈ Bs, 0 < B)
    (h : ∀ D, 0 < D → f D = g D) :
    combinedDenominatorSimplexAverage A Bs f = combinedDenominatorSimplexAverage A Bs g := by
  induction Bs generalizing f g with
  | nil => exact h A hA
  | cons B Bs ih =>
    rw [List.forall_mem_cons] at hBs
    rw [combinedDenominatorSimplexAverage_cons, combinedDenominatorSimplexAverage_cons]
    apply ih hBs.2
    intro D hD
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    exact congrArg (_ * ·) (h _ (combinedDenominator_pos hD hBs.1 hx))

/-- A parameter-independent factor can be taken outside the simplex integral. -/
lemma combinedDenominatorSimplexAverage_const_mul
    (A : ℝ) (Bs : List ℝ) (c : ℝ) (f : ℝ → ℝ) :
    combinedDenominatorSimplexAverage A Bs (fun D => c * f D) =
      c * combinedDenominatorSimplexAverage A Bs f := by
  induction Bs generalizing f with
  | nil => rfl
  | cons B Bs ih =>
    rw [combinedDenominatorSimplexAverage_cons, combinedDenominatorSimplexAverage_cons, ← ih]
    congr 1
    funext D
    simp only [mul_left_comm (_ ^ Bs.length) c, intervalIntegral.integral_const_mul]
    ring

/-- The product of scalar propagators with positive denominators equals the simplex average
of the combined propagator raised to the total number of propagators `Bs.length + 1`,
counting the first denominator `A` and the possibly empty list `Bs` of remaining denominators. -/
lemma scalarPropagator_mul_prod_eq_combinedDenominatorSimplexAverage
    (hA : 0 < A) (hBs : ∀ B ∈ Bs, 0 < B) :
    scalarPropagator A * (Bs.map scalarPropagator).prod =
      combinedDenominatorSimplexAverage A Bs (fun D => scalarPropagator D ^ (Bs.length + 1)) := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    rw [List.forall_mem_cons] at hBs
    rw [List.map_cons, List.prod_cons, mul_left_comm, ih hBs.2,
      ← combinedDenominatorSimplexAverage_const_mul, combinedDenominatorSimplexAverage_cons]
    apply combinedDenominatorSimplexAverage_congr hA hBs.2
    intro D hD
    simpa only [List.length_cons, mul_comm (scalarPropagator B)] using
      scalarPropagator_pow_mul_eq_mul_integral hD hBs.1 Bs.length

/-- Keeping the first denominator `A` fixed, permuting the remaining positive denominators
leaves the simplex integral of the combined propagator power unchanged. -/
lemma combinedDenominatorSimplexAverage_scalarPropagator_pow_perm {Cs : List ℝ} (hA : 0 < A)
    (hBs : ∀ B ∈ Bs, 0 < B) (hp : Bs.Perm Cs) :
    combinedDenominatorSimplexAverage A Bs (fun D => scalarPropagator D ^ (Bs.length + 1)) =
      combinedDenominatorSimplexAverage A Cs (fun D => scalarPropagator D ^ (Cs.length + 1)) := by
  have hCs : ∀ C ∈ Cs, 0 < C := fun C hC => hBs C (hp.mem_iff.mpr hC)
  rw [← scalarPropagator_mul_prod_eq_combinedDenominatorSimplexAverage hA hBs,
    ← scalarPropagator_mul_prod_eq_combinedDenominatorSimplexAverage hA hCs,
    (hp.map scalarPropagator).prod_eq]

/-- The factorial in the Feynman measure gives the simplex unit total weight. -/
lemma combinedDenominatorSimplexAverage_one (A : ℝ) (Bs : List ℝ) :
    combinedDenominatorSimplexAverage A Bs (fun _ => 1) = 1 := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih =>
    rw [combinedDenominatorSimplexAverage_cons]
    have h := scalarPropagator_pow_mul_eq_mul_integral (A := 1) (B := 1)
      zero_lt_one zero_lt_one Bs.length
    simp only [combinedDenominator_self, scalarPropagator_one, one_pow, mul_one] at h
    simp only [mul_one, ← h, ih]

end FeynmanParametrisation
