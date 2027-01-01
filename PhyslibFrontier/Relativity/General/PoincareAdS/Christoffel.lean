/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibFrontier.Relativity.General.PoincareAdS.CoordinateMetric
/-!

# The Christoffel symbols of anti-de Sitter space

## i. Overview

The Christoffel symbols `Γ^c_ab = ½ g^cd (∂_a g_db + ∂_b g_da - ∂_d g_ab)` of the anti-de Sitter
metric are those of `GeneralRelativity.christoffel` for anti-de Sitter space as a coordinate
metric.
In Poincaré coordinates the metric depends only on `z`. Every Christoffel symbol is `-1/z` times a
constant. Explicitly, `Γ^c_ab = -(1/z) (δ_a^z δ^c_b + δ_b^z δ^c_a - δ^c_z η_ab)`.

## ii. Key results

- `PoincareAdS.christoffel` : the Christoffel symbols of the anti-de Sitter metric.
- `PoincareAdS.christoffel_eq` : the Christoffel symbols are `-1/z` times a constant.
- `PoincareAdS.partialDerivative_christoffel` : the coordinate derivatives of the Christoffel
  symbols.

## iii. Table of contents

- A. The Christoffel symbols
- B. Their value and derivatives in Poincaré coordinates

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equation (2.1),
  the anti-de Sitter metric in Poincaré coordinates, <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>.
  [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The Christoffel symbols

-/

/-- The Christoffel symbol `Γ^c_ab` of the anti-de Sitter metric at the point `p`. -/
noncomputable def christoffel (p : Option ι → ℝ) (c a b : Option ι) : ℝ :=
  GeneralRelativity.christoffel A.coordinateMetric p c a b

/-- The constant `δ_a^z δ^c_b + δ_b^z δ^c_a - δ^c_z η_ab` that multiplies `-1/z` in the Christoffel
symbol `Γ^c_ab` of anti-de Sitter space. -/
def christoffelCoefficient (c a b : Option ι) : ℝ :=
  (if a = none ∧ c = b then 1 else 0) + (if b = none ∧ c = a then 1 else 0) -
    (if c = none ∧ a = b then A.flatMetricSign a else 0)

omit [Fintype ι] in
lemma christoffelCoefficient_self_left (c d : Option ι) :
    A.christoffelCoefficient c c d = if d = none then 1 else 0 := by
  rcases c with _ | γ <;> rcases d with _ | δ <;> simp [christoffelCoefficient]

omit [Fintype ι] in
lemma christoffelCoefficient_self_right (a c : Option ι) :
    A.christoffelCoefficient c a c = if a = none then 1 else 0 := by
  rcases c with _ | γ <;> rcases a with _ | α <;> simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_none_none_none :
    A.christoffelCoefficient none none none = 1 := by
  simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_none_none_some (β : ι) :
    A.christoffelCoefficient none none (some β) = 0 := by
  simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_none_some_none (α : ι) :
    A.christoffelCoefficient none (some α) none = 0 := by
  simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_none_some_some (α β : ι) :
    A.christoffelCoefficient none (some α) (some β) = -(if α = β then A.signature α else 0) := by
  simp [christoffelCoefficient, flatMetricSign]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_some_none_none (γ : ι) :
    A.christoffelCoefficient (some γ) none none = 0 := by
  simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_some_none_some (γ β : ι) :
    A.christoffelCoefficient (some γ) none (some β) = if γ = β then 1 else 0 := by
  simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_some_some_none (γ α : ι) :
    A.christoffelCoefficient (some γ) (some α) none = if γ = α then 1 else 0 := by
  simp [christoffelCoefficient]

omit [Fintype ι] in
@[simp]
lemma christoffelCoefficient_some_some_some (γ α β : ι) :
    A.christoffelCoefficient (some γ) (some α) (some β) = 0 := by
  simp [christoffelCoefficient]

/-!

## B. Their value and derivatives in Poincaré coordinates

-/

/-- Each Christoffel symbol of anti-de Sitter space in Poincaré coordinates is a constant divided
by the Poincaré coordinate `z`. -/
lemma christoffel_eq {p : Option ι → ℝ} (hp : 0 < p none) (c a b : Option ι) :
    A.christoffel p c a b = -(1 / p none) * A.christoffelCoefficient c a b := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  have hz : p none ≠ 0 := hp.ne'
  rw [christoffel,
    GeneralRelativity.christoffel_of_diagonal (fun _ _ h => A.inverseMetric_of_ne p h)]
  simp only [coordinateMetric_components, coordinateMetric_inverse, partialDerivative_metric A hp,
    inverseMetric_self]
  rcases c with _ | γ <;> rcases a with _ | α <;> rcases b with _ | β
  all_goals simp
  · field_simp
  · split_ifs
    · field_simp
    · rfl
  all_goals
    split_ifs with h
    · subst h
      have hσ := A.signature_mul_self γ
      field_simp
      linear_combination -hσ
    · rfl

/-- The Christoffel symbols of anti-de Sitter space change only along the Poincaré coordinate `z`.
-/
lemma partialDerivative_christoffel {p : Option ι → ℝ} (hp : 0 < p none) (x c a b : Option ι) :
    partialDerivative x (fun q => A.christoffel q c a b) p =
      if x = none then 1 / p none ^ 2 * A.christoffelCoefficient c a b else 0 := by
  refine partialDerivative_of_eventuallyEq
    (g := fun y => -(1 / y) * A.christoffelCoefficient c a b) (Ioi_mem_nhds hp)
    (fun q hq => A.christoffel_eq hq c a b) ?_ x
  have h := ((hasDerivAt_inv hp.ne').const_mul (-1 : ℝ)).mul_const
    (A.christoffelCoefficient c a b)
  convert h using 1
  · ext y
    simp
  · simp

end PoincareAdS

end GeneralRelativity
