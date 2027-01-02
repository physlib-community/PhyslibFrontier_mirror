/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointWittenDiagramAtInfinityConvergence
/-!

# Convergence of the three-point Witten diagram

## i. Overview

The three-point Witten diagram of a cubic scalar interaction in Euclidean anti-de Sitter space of
dimension `d + 1` is an integral over the bulk vertex of three bulk-to-boundary propagators, of
scaling dimensions `Δ i`. For three distinct boundary points the integral converges exactly when
each scaling dimension is less than the sum of the other two and the three together exceed `d`.
The diagram, without its coupling and sign, is then positive. This matters because only a
convergent diagram is a finite three-point function of the boundary theory, equal to its
coefficient divided by powers of the separations of the boundary points. Lean gives a divergent
integral the value zero, which has no physical meaning.

Each of the four conditions guards against one divergence of the bulk integral. When a scaling
dimension is not less than the sum of the other two, the integral diverges where the bulk vertex
approaches the boundary point of that operator. When the three together do not exceed `d`, it
diverges where the vertex approaches the rest of the boundary. Both are shown after a translation
and an inversion, which move the third boundary point to infinity and preserve the volume of
anti-de Sitter space.

Read backwards, the same inversion gives the range of convergence of the diagram with its third
operator at infinity and the other two at distinct boundary points. It converges under the same
four conditions, for scaling dimensions of any sign.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagram_pos` : the diagram is positive where it converges.
- `EuclideanAdS.integrable_prod_scalarBulkToBoundaryPropagator` : the diagram converges under the
  four conditions.
- `EuclideanAdS.integrable_prod_scalarBulkToBoundaryPropagator_iff_inversion` : it converges
  exactly when the diagram with its third operator at infinity does, at the inverted points.
- `EuclideanAdS.integrable_prod_scalarBulkToBoundaryPropagator_iff` : the diagram converges
  exactly under the four conditions.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_ne` : so does the
  diagram with its third operator at infinity.

## iii. Table of contents

- A. Positivity and convergence
- B. Convergence under permutations, translations and the inversion
- C. The range of convergence
- D. The range of convergence with one operator at infinity

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (18), the three-point amplitude, and
  equation (25), its coefficient. The reference does not discuss where the integral converges.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {y : Fin 3 → Space d}

/-!

## A. Positivity and convergence

-/

/-- The three-point Witten diagram of three distinct boundary points, without its coupling and
sign, is positive when each scaling dimension is less than the sum of the other two and the three
together exceed the dimension of the boundary. -/
lemma threePointWittenDiagram_pos (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (h₀₁ : y 0 ≠ y 1) (h₀₂ : y 0 ≠ y 2)
    (h₁₂ : y 1 ≠ y 2) : 0 < A.threePointWittenDiagram Δ y := by
  rw [A.threePointWittenDiagram_eq_threePointCoefficient_div_dist_rpow h₀ h₁ h₂ hd h₀₁ h₀₂ h₁₂]
  exact div_pos (A.threePointCoefficient_pos h₀ h₁ h₂ hd) (mul_pos (mul_pos
    (rpow_pos_of_pos (dist_pos.mpr h₀₁) _) (rpow_pos_of_pos (dist_pos.mpr h₁₂) _))
    (rpow_pos_of_pos (dist_pos.mpr h₀₂.symm) _))

/-- The integral over anti-de Sitter space in the three-point Witten diagram of three distinct
boundary points converges, when each scaling dimension is less than the sum of the other two and
the three together exceed the dimension of the boundary. -/
lemma integrable_prod_scalarBulkToBoundaryPropagator (h₀ : Δ 0 < Δ 1 + Δ 2)
    (h₁ : Δ 1 < Δ 2 + Δ 0) (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (h₀₁ : y 0 ≠ y 1)
    (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p) A.volumeMeasure := by
  have h := (A.threePointWittenDiagram_pos h₀ h₁ h₂ hd h₀₁ h₀₂ h₁₂).ne'
  rw [A.threePointWittenDiagram_eq] at h
  exact .of_integral_ne_zero h

/-!

## B. Convergence under permutations, translations and the inversion

-/

/-- The three-point Witten diagram converges at three translated boundary points exactly when it
converges at the original three points. -/
lemma integrable_prod_scalarBulkToBoundaryPropagator_add_iff (a : Space d) :
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i + a) p)
      A.volumeMeasure ↔
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p) A.volumeMeasure :=
  ((A.measurePreserving_volumeMeasure_add a).integrable_comp_emb
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight a)).measurableEmbedding).symm.trans
    (integrable_congr (ae_of_all _ fun _ => Finset.prod_congr rfl fun _ _ =>
      scalarBulkToBoundaryPropagator_add a))

/-- The three-point Witten diagram converges at the three boundary operators taken in another
order exactly when it converges in the original order. -/
lemma integrable_prod_scalarBulkToBoundaryPropagator_comp_perm_iff (σ : Equiv.Perm (Fin 3)) :
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator ((Δ ∘ σ) i) ((y ∘ σ) i) p)
      A.volumeMeasure ↔
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p) A.volumeMeasure :=
  integrable_congr (ae_of_all _ fun p =>
    Equiv.prod_comp σ fun i => scalarBulkToBoundaryPropagator (Δ i) (y i) p)

/-- The three-point Witten diagram converges exactly when the diagram with its third operator at
infinity converges, at the positions of the other two boundary points relative to the third,
inverted in the unit sphere. -/
lemma integrable_prod_scalarBulkToBoundaryPropagator_iff_inversion (h₀₂ : y 0 ≠ y 2)
    (h₁₂ : y 1 ≠ y 2) :
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p) A.volumeMeasure ↔
    Integrable (fun p : ℝ × Space d =>
      scalarBulkToBoundaryPropagator (Δ 0) (EuclideanGeometry.inversion 0 1 (y 0 - y 2)) p *
      scalarBulkToBoundaryPropagator (Δ 1) (EuclideanGeometry.inversion 0 1 (y 1 - y 2)) p *
      p.1 ^ Δ 2) A.volumeMeasure := by
  have h₀ : y 0 - y 2 ≠ 0 := sub_ne_zero.mpr h₀₂
  have h₁ : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr h₁₂
  have ha := A.integrable_prod_scalarBulkToBoundaryPropagator_add_iff (Δ := Δ)
    (y := fun i => y i - y 2) (y 2)
  simp only [sub_add_cancel] at ha
  refine ha.trans ((A.measurePreserving_volumeMeasure_inversion.integrable_comp_emb
    measurableEmbedding_inversion).symm.trans ((integrable_congr ?_).trans
      (integrable_const_mul_iff (IsUnit.mk0 _ (mul_pos
        (rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr h₀) 2) (-Δ 0))
        (rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr h₁) 2) (-Δ 1))).ne') _)))
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  rw [Function.comp_apply, Fin.prod_univ_three, sub_self,
    scalarBulkToBoundaryPropagator_zero_inversion hp,
    scalarBulkToBoundaryPropagator_apply_inversion hp h₀,
    scalarBulkToBoundaryPropagator_apply_inversion hp h₁]
  ring

/-!

## C. The range of convergence

-/

/-- The integral over anti-de Sitter space in the three-point Witten diagram of three distinct
boundary points diverges, when the three scaling dimensions together do not exceed the dimension
of the boundary. -/
lemma not_integrable_prod_scalarBulkToBoundaryPropagator (hd : Δ 0 + Δ 1 + Δ 2 ≤ d)
    (h₀₁ : y 0 ≠ y 1) (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    ¬ Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p)
      A.volumeMeasure := by
  rw [A.integrable_prod_scalarBulkToBoundaryPropagator_iff_inversion h₀₂ h₁₂]
  exact A.not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow hd fun h =>
    h₀₁ (sub_left_injective ((EuclideanGeometry.inversion_injective 0 one_ne_zero) h))

/-- The integral over anti-de Sitter space in the three-point Witten diagram diverges, when the
scaling dimension of the third operator is not less than the sum of the other two and the third
boundary point differs from the other two. -/
lemma not_integrable_prod_scalarBulkToBoundaryPropagator_of_add_le (hΔ : Δ 0 + Δ 1 ≤ Δ 2)
    (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    ¬ Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p)
      A.volumeMeasure := by
  rw [A.integrable_prod_scalarBulkToBoundaryPropagator_iff_inversion h₀₂ h₁₂]
  exact A.not_integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_of_add_le hΔ

/-- The three-point Witten diagram of three distinct boundary points converges exactly when each
scaling dimension is less than the sum of the other two and the three together exceed the
dimension of the boundary. -/
lemma integrable_prod_scalarBulkToBoundaryPropagator_iff (h₀₁ : y 0 ≠ y 1) (h₀₂ : y 0 ≠ y 2)
    (h₁₂ : y 1 ≠ y 2) :
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p) A.volumeMeasure ↔
      (Δ 0 < Δ 1 + Δ 2 ∧ Δ 1 < Δ 2 + Δ 0 ∧ Δ 2 < Δ 0 + Δ 1) ∧ d < Δ 0 + Δ 1 + Δ 2 := by
  refine ⟨fun h => ?_, fun h => A.integrable_prod_scalarBulkToBoundaryPropagator
    h.1.1 h.1.2.1 h.1.2.2 h.2 h₀₁ h₀₂ h₁₂⟩
  have h₀₂₁ : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h₁₂₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> by_contra hΔ <;> rw [not_lt] at hΔ
  · exact A.not_integrable_prod_scalarBulkToBoundaryPropagator_of_add_le
      (Δ := Δ ∘ Equiv.swap 0 2) (y := y ∘ Equiv.swap 0 2) (by simpa [h₀₂₁, add_comm] using hΔ)
      (by simpa using h₀₂.symm) (by simpa [h₀₂₁] using h₀₁.symm)
      ((A.integrable_prod_scalarBulkToBoundaryPropagator_comp_perm_iff _).mpr h)
  · exact A.not_integrable_prod_scalarBulkToBoundaryPropagator_of_add_le
      (Δ := Δ ∘ Equiv.swap 1 2) (y := y ∘ Equiv.swap 1 2) (by simpa [h₁₂₀, add_comm] using hΔ)
      (by simpa [h₁₂₀] using h₀₁) (by simpa using h₁₂.symm)
      ((A.integrable_prod_scalarBulkToBoundaryPropagator_comp_perm_iff _).mpr h)
  · exact A.not_integrable_prod_scalarBulkToBoundaryPropagator_of_add_le hΔ h₀₂ h₁₂ h
  · exact A.not_integrable_prod_scalarBulkToBoundaryPropagator hΔ h₀₁ h₀₂ h₁₂ h

/-!

## D. The range of convergence with one operator at infinity

-/

/-- The three-point Witten diagram with its third operator at infinity and the other two at
distinct boundary points converges exactly when each scaling dimension is less than the sum of the
other two and the three together exceed the dimension of the boundary. -/
lemma integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_iff_of_ne {y₀ y₁ : Space d}
    (hy : y₀ ≠ y₁) :
    Integrable (fun p : ℝ × Space d => scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
      scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) A.volumeMeasure ↔
      (Δ 0 < Δ 1 + Δ 2 ∧ Δ 1 < Δ 2 + Δ 0 ∧ Δ 2 < Δ 0 + Δ 1) ∧ d < Δ 0 + Δ 1 + Δ 2 := by
  have h₁ : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hy
  have h₀ : y₀ - y₁ + (y₀ - y₁) ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero h₁
  have hw (v : Space d) (hv : v ≠ 0) : EuclideanGeometry.inversion 0 1 v ≠ 0 :=
    (EuclideanGeometry.inversion_eq_center one_ne_zero).not.mpr hv
  have ha := A.integrable_scalarBulkToBoundaryPropagator_mul_mul_rpow_add_iff (Δ := Δ)
    (y₀ := y₀ - y₁ + (y₀ - y₁)) (y₁ := y₀ - y₁) (y₁ - (y₀ - y₁))
  have hi := A.integrable_prod_scalarBulkToBoundaryPropagator_iff_inversion (Δ := Δ)
    (y := ![EuclideanGeometry.inversion 0 1 (y₀ - y₁ + (y₀ - y₁)),
      EuclideanGeometry.inversion 0 1 (y₀ - y₁), 0]) (hw _ h₀) (hw _ h₁)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
    EuclideanGeometry.inversion_inversion (0 : Space d) (one_ne_zero (α := ℝ))] at hi
  rw [show y₀ - y₁ + (y₀ - y₁) + (y₁ - (y₀ - y₁)) = y₀ by abel,
    show y₀ - y₁ + (y₁ - (y₀ - y₁)) = y₁ by abel] at ha
  rw [ha, ← hi]
  exact A.integrable_prod_scalarBulkToBoundaryPropagator_iff
    (fun h => h₁ (add_eq_right.mp (EuclideanGeometry.inversion_injective 0 one_ne_zero h)))
    (hw _ h₀) (hw _ h₁)

end EuclideanAdS
