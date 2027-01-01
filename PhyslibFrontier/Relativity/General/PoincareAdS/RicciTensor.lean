/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.Christoffel
public import PhyslibFrontier.Relativity.General.CoordinateMetric.RicciTensor
/-!

# The Ricci tensor of anti-de Sitter space

## i. Overview

The Ricci tensor `R_ab = ∂_c Γ^c_ab - ∂_b Γ^c_ac + Γ^c_cd Γ^d_ab - Γ^c_bd Γ^d_ac` of the anti-de
Sitter metric is that of `GeneralRelativity.ricciTensor` for anti-de Sitter space as a coordinate
metric. Anti-de Sitter space is maximally symmetric, so its Ricci tensor is proportional to the
metric. The constant of proportionality is `-d/L²`. Here `d` is the number of coordinates along the
boundary and `L` is the anti-de Sitter radius.

## ii. Key results

- `PoincareAdS.ricciTensor` : the Ricci tensor.
- `PoincareAdS.ricciTensor_eq` : the Ricci tensor is `-(d/L²)` times the metric.

## iii. Table of contents

- A. The Ricci tensor
- B. The Ricci tensor of anti-de Sitter space

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equation (2.3),
  the Ricci tensor of anti-de Sitter space is proportional to the metric,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The Ricci tensor

-/

/-- The Ricci tensor `R_ab` of the anti-de Sitter metric at the point `p`. -/
noncomputable def ricciTensor (p : Option ι → ℝ) (a b : Option ι) : ℝ :=
  GeneralRelativity.ricciTensor A.coordinateMetric p a b

lemma ricciTensor_eq_sum (p : Option ι → ℝ) (a b : Option ι) :
    A.ricciTensor p a b =
      ∑ c, partialDerivative c (fun q => A.christoffel q c a b) p -
        ∑ c, partialDerivative b (fun q => A.christoffel q c a c) p +
        ∑ c, ∑ d, A.christoffel p c c d * A.christoffel p d a b -
        ∑ c, ∑ d, A.christoffel p c b d * A.christoffel p d a c :=
  rfl

/-- The Ricci tensor of anti-de Sitter space in Poincaré coordinates times `z²`, where `z` is the
Poincaré coordinate. It does not depend on the point. -/
def ricciCoefficient (a b : Option ι) : ℝ :=
  A.christoffelCoefficient none a b -
    (if b = none then ∑ c, A.christoffelCoefficient c a c else 0) +
    ∑ c, ∑ d, A.christoffelCoefficient c c d * A.christoffelCoefficient d a b -
    ∑ c, ∑ d, A.christoffelCoefficient c b d * A.christoffelCoefficient d a c

/-!

## B. The Ricci tensor of anti-de Sitter space

-/

lemma ricciTensor_eq_ricciCoefficient {p : Option ι → ℝ} (hp : 0 < p none) (a b : Option ι) :
    A.ricciTensor p a b = 1 / p none ^ 2 * A.ricciCoefficient a b := by
  have hz : p none ≠ 0 := hp.ne'
  have h2 : ∑ c, partialDerivative b (fun q => A.christoffel q c a c) p =
      1 / p none ^ 2 * (if b = none then ∑ c, A.christoffelCoefficient c a c else 0) := by
    simp only [partialDerivative_christoffel A hp]
    split_ifs
    · exact (Finset.mul_sum _ _ _).symm
    · simp
  have h3 : ∑ c, ∑ d, A.christoffel p c c d * A.christoffel p d a b =
      1 / p none ^ 2 *
        ∑ c, ∑ d, A.christoffelCoefficient c c d * A.christoffelCoefficient d a b := by
    simp only [Finset.mul_sum, christoffel_eq A hp]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    field_simp
  have h4 : ∑ c, ∑ d, A.christoffel p c b d * A.christoffel p d a c =
      1 / p none ^ 2 *
        ∑ c, ∑ d, A.christoffelCoefficient c b d * A.christoffelCoefficient d a c := by
    simp only [Finset.mul_sum, christoffel_eq A hp]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    field_simp
  rw [ricciTensor_eq_sum, h2, h3, h4]
  simp only [partialDerivative_christoffel A hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ricciCoefficient]
  ring

/-- The Ricci tensor of anti-de Sitter space times the square of the Poincaré coordinate `z` equals
minus the number of boundary coordinates times the flat metric `η_ab`. -/
lemma ricciCoefficient_eq (a b : Option ι) :
    A.ricciCoefficient a b = -(Fintype.card ι) * (if a = b then A.flatMetricSign a else 0) := by
  simp only [ricciCoefficient, christoffelCoefficient_self_left, christoffelCoefficient_self_right]
  rcases a with _ | α <;> rcases b with _ | β
  all_goals
    simp [Fintype.sum_option]
  rcases eq_or_ne α β with rfl | h
  · simp
    ring
  · simp [h, Ne.symm h]

/-- The Ricci tensor of anti-de Sitter space is the metric times `-d/L²`, where `d` is the number
of boundary coordinates and `L` is the anti-de Sitter radius. -/
lemma ricciTensor_eq {p : Option ι → ℝ} (hp : 0 < p none) (a b : Option ι) :
    A.ricciTensor p a b = -(Fintype.card ι / A.radius ^ 2) * A.metric p a b := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  have hz : p none ≠ 0 := hp.ne'
  rw [ricciTensor_eq_ricciCoefficient A hp, ricciCoefficient_eq]
  by_cases hab : a = b
  · subst hab
    simp only [metric_self, ite_true]
    field_simp
  · simp [hab]

lemma ricciTensor_coordinateMetric_eq {p : Option ι → ℝ} (hp : 0 < p none) (a b : Option ι) :
    GeneralRelativity.ricciTensor A.coordinateMetric p a b =
      -(Fintype.card ι / A.radius ^ 2) * A.coordinateMetric.components p a b :=
  A.ricciTensor_eq hp a b

end PoincareAdS

end GeneralRelativity
