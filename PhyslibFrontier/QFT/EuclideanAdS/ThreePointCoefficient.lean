/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointSchwingerIntegrand
public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointWittenDiagram
/-!

# The coefficient of the holographic three-point function

## i. Overview

Conformal symmetry fixes how the tree-level three-point Witten diagram of a cubic scalar
interaction in Euclidean anti-de Sitter space of dimension `d + 1` depends on its three boundary
points. What is left is one number, the coefficient of the three-point function. It depends on the
three scaling dimensions `Δ i`, on `d` and on the radius of anti-de Sitter space. It is a product
of Gamma functions. We leave out the coupling, the sign and the normalisation constants of the
bulk-to-boundary propagators.

The integral over anti-de Sitter space converges when each scaling dimension is less than the sum
of the other two and the three together exceed `d`. The coefficient is then the value of the
diagram with one operator at infinity and the other two at unit separation. Dividing it by the
powers of the separations of three distinct boundary points gives the diagram itself.

## ii. Key results

- `EuclideanAdS.threePointCoefficient` : the coefficient, as a function of the scaling dimensions.
- `EuclideanAdS.threePointCoefficient_comp_perm` : it is unchanged when the three operators are
  permuted.
- `EuclideanAdS.threePointWittenDiagramAtInfinity_eq_threePointCoefficient` : it is the diagram
  with one operator at infinity and the other two at unit separation.
- `EuclideanAdS.threePointWittenDiagram_eq_threePointCoefficient_div_dist_rpow` : the three-point
  Witten diagram in closed form.

## iii. Table of contents

- A. The coefficient
- B. The diagram with one operator at infinity
- C. The three-point Witten diagram

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (22) and (23), the diagram with one operator
  at infinity, and equations (20) and (25), the three-point amplitude and its coefficient. The
  coefficient here is that of equation (23); equation (25) also has the sign and the normalisation
  constants of the propagators.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {y : Fin 3 → Space d} {y₀ y₁ u : Space d}

/-!

## A. The coefficient

-/

/-- The coefficient of the tree-level three-point function of three scalar operators of scaling
dimensions `Δ i`, from a cubic interaction in Euclidean anti-de Sitter space with a boundary of
dimension `d`, as a product of Gamma functions. Where the three-point Witten diagram converges, it
is that diagram with its dependence on the boundary points divided out. The diagram is the one of
unnormalised bulk-to-boundary propagators, without its coupling and sign. -/
def threePointCoefficient (Δ : Fin 3 → ℝ) : ℝ :=
  A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 * Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2) *
    (Gamma ((Δ 0 + Δ 1 - Δ 2) / 2) * Gamma ((Δ 1 + Δ 2 - Δ 0) / 2) *
      Gamma ((Δ 2 + Δ 0 - Δ 1) / 2)) / (Gamma (Δ 0) * Gamma (Δ 1) * Gamma (Δ 2))

lemma threePointCoefficient_eq (Δ : Fin 3 → ℝ) :
    A.threePointCoefficient Δ =
      A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 * Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2) *
        (Gamma ((Δ 0 + Δ 1 - Δ 2) / 2) * Gamma ((Δ 1 + Δ 2 - Δ 0) / 2) *
          Gamma ((Δ 2 + Δ 0 - Δ 1) / 2)) / (Gamma (Δ 0) * Gamma (Δ 1) * Gamma (Δ 2)) := rfl

/-- The coefficient of the holographic three-point function, without its coupling and sign, is
positive when each scaling dimension is less than the sum of the other two and the three together
exceed the dimension of the boundary. -/
lemma threePointCoefficient_pos (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) : 0 < A.threePointCoefficient Δ := by
  have hr := A.radius_pos
  have hΓ (x : ℝ) (hx : 0 < x) : 0 < Gamma x := Gamma_pos_of_pos hx
  rw [threePointCoefficient_eq]
  exact div_pos (mul_pos (mul_pos (by positivity) (hΓ _ (by linarith)))
    (mul_pos (mul_pos (hΓ _ (by linarith)) (hΓ _ (by linarith))) (hΓ _ (by linarith))))
    (mul_pos (mul_pos (hΓ _ (by linarith)) (hΓ _ (by linarith))) (hΓ _ (by linarith)))

/-- The coefficient of the holographic three-point function, written with sums and products of
Gamma functions over the three operators. -/
lemma threePointCoefficient_eq_prod (Δ : Fin 3 → ℝ) :
    A.threePointCoefficient Δ =
      A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 * Gamma ((∑ i, Δ i - d) / 2) *
        (∏ i, Gamma ((∑ j, Δ j) / 2 - Δ i)) / ∏ i, Gamma (Δ i) := by
  rw [threePointCoefficient_eq, Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three,
    show (Δ 0 + Δ 1 + Δ 2) / 2 - Δ 0 = (Δ 1 + Δ 2 - Δ 0) / 2 by ring,
    show (Δ 0 + Δ 1 + Δ 2) / 2 - Δ 1 = (Δ 2 + Δ 0 - Δ 1) / 2 by ring,
    show (Δ 0 + Δ 1 + Δ 2) / 2 - Δ 2 = (Δ 0 + Δ 1 - Δ 2) / 2 by ring]
  ring

/-- The coefficient of the holographic three-point function is unchanged when the scaling
dimensions of the three operators are permuted. -/
lemma threePointCoefficient_comp_perm (σ : Equiv.Perm (Fin 3)) :
    A.threePointCoefficient (Δ ∘ σ) = A.threePointCoefficient Δ := by
  simp only [threePointCoefficient_eq_prod, Function.comp_apply]
  rw [Equiv.sum_comp σ Δ, Equiv.prod_comp σ fun i => Gamma ((∑ j, Δ j) / 2 - Δ i),
    Equiv.prod_comp σ fun i => Gamma (Δ i)]

/-!

## B. The diagram with one operator at infinity

-/

/-- The three-point Witten diagram with its third operator at infinity and the other two at unit
separation is the coefficient of the holographic three-point function, when each scaling dimension
is less than the sum of the other two and the three together exceed the dimension of the
boundary. -/
lemma threePointWittenDiagramAtInfinity_eq_threePointCoefficient (h₀ : Δ 0 < Δ 1 + Δ 2)
    (h₁ : Δ 1 < Δ 2 + Δ 0) (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (hu : ‖u‖ = 1) :
    A.threePointWittenDiagramAtInfinity Δ u 0 = A.threePointCoefficient Δ := by
  have hΓ₀ := Gamma_pos_of_pos (show 0 < Δ 0 by linarith)
  have hΓ₁ := Gamma_pos_of_pos (show 0 < Δ 1 by linarith)
  have hΓ₂ := Gamma_pos_of_pos (show 0 < Δ 2 by linarith)
  refine mul_left_cancel₀ (mul_pos hΓ₀ hΓ₁).ne' ?_
  rw [A.threePointWittenDiagramAtInfinity_eq_integral_threePointSchwingerIntegrand
    (by linarith) (by linarith) hd hu, integral_threePointSchwingerIntegrand h₀ h₁ h₂,
    threePointCoefficient_eq]
  field_simp

/-- The three-point Witten diagram with its third operator at infinity is the coefficient of the
holographic three-point function times a power of the separation of the other two boundary points,
when each scaling dimension is less than the sum of the other two and the three together exceed
the dimension of the boundary. -/
lemma threePointWittenDiagramAtInfinity_eq_dist_rpow_mul_threePointCoefficient
    (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0) (h₂ : Δ 2 < Δ 0 + Δ 1)
    (hd : d < Δ 0 + Δ 1 + Δ 2) (hy : y₀ ≠ y₁) :
    A.threePointWittenDiagramAtInfinity Δ y₀ y₁ =
      dist y₀ y₁ ^ (Δ 2 - Δ 0 - Δ 1) * A.threePointCoefficient Δ := by
  have : Nontrivial (Space d) := ⟨⟨y₀, y₁, hy⟩⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (Space d) zero_le_one
  rw [A.threePointWittenDiagramAtInfinity_eq_dist_rpow_mul hu hy,
    A.threePointWittenDiagramAtInfinity_eq_threePointCoefficient h₀ h₁ h₂ hd hu]

/-!

## C. The three-point Witten diagram

-/

/-- The three-point Witten diagram of three distinct boundary points is the coefficient of the
holographic three-point function divided by powers of the separations of the points, when each
scaling dimension is less than the sum of the other two and the three together exceed the
dimension of the boundary. -/
lemma threePointWittenDiagram_eq_threePointCoefficient_div_dist_rpow (h₀ : Δ 0 < Δ 1 + Δ 2)
    (h₁ : Δ 1 < Δ 2 + Δ 0) (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (h₀₁ : y 0 ≠ y 1)
    (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    A.threePointWittenDiagram Δ y = A.threePointCoefficient Δ /
      (dist (y 0) (y 1) ^ (Δ 0 + Δ 1 - Δ 2) * dist (y 1) (y 2) ^ (Δ 1 + Δ 2 - Δ 0) *
        dist (y 2) (y 0) ^ (Δ 2 + Δ 0 - Δ 1)) := by
  have : Nontrivial (Space d) := ⟨⟨y 0, y 1, h₀₁⟩⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (Space d) zero_le_one
  rw [A.threePointWittenDiagram_eq_div_dist_rpow hu h₀₁ h₀₂ h₁₂,
    A.threePointWittenDiagramAtInfinity_eq_threePointCoefficient h₀ h₁ h₂ hd hu]

end EuclideanAdS
