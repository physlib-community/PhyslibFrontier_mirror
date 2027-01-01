/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.EinsteinTensor
public import PhyslibFrontier.Relativity.General.CoordinateMetric.VacuumEinsteinEquation
/-!

# The cosmological constant of anti-de Sitter space

## i. Overview

The cosmological constant `Λ` measures the energy density of empty space. It curves spacetime even
when there is no matter, through the vacuum Einstein equation `G_ab + Λ g_ab = 0`. Here `G_ab` is
the Einstein tensor and `g_ab` is the metric. A negative cosmological constant gives anti-de Sitter
space.

Anti-de Sitter space in Poincaré coordinates solves the vacuum Einstein equation with the
cosmological constant `Λ = -d(d-1)/(2L²)`. Here `d` is the number of coordinates along the boundary
and `L` is the anti-de Sitter radius. No other value of the cosmological constant is possible.

## ii. Key results

- `PoincareAdS.cosmologicalConstant` : the cosmological constant `Λ = -d(d-1)/(2L²)`.
- `PoincareAdS.vacuumEinsteinEquation_coordinateMetric` : anti-de Sitter space solves the vacuum
  Einstein equation.
- `PoincareAdS.vacuumEinsteinEquation_coordinateMetric_iff` : it does so only for this cosmological
  constant.
- `PoincareAdS.einsteinTensor_add_cosmologicalConstant_mul_metric_eq_zero` : the vacuum Einstein
  equation in components.

## iii. Table of contents

- A. The cosmological constant
- B. The vacuum Einstein equation

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equations (2.2)
  and (2.3) and the relation `-2Λ = d(d-1)/L²` between them,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The cosmological constant

-/

/-- The cosmological constant `Λ = -d(d-1)/(2L²)` of anti-de Sitter space, where `d` is the number
of boundary coordinates and `L` is the anti-de Sitter radius. -/
noncomputable def cosmologicalConstant : ℝ :=
  -(Fintype.card ι * (Fintype.card ι - 1) / (2 * A.radius ^ 2))

/-!

## B. The vacuum Einstein equation

-/

/-- Anti-de Sitter space in Poincaré coordinates solves the vacuum Einstein equation with its
cosmological constant. -/
lemma vacuumEinsteinEquation_coordinateMetric :
    VacuumEinsteinEquation A.coordinateMetric A.cosmologicalConstant := by
  have h := vacuumEinsteinEquation_of_ricciTensor_eq (g := A.coordinateMetric)
    (fun _ hp => A.ricciTensor_coordinateMetric_eq hp)
  have hΛ : A.cosmologicalConstant =
      (Fintype.card (Option ι) / 2 - 1) * -(Fintype.card ι / A.radius ^ 2) := by
    simp only [cosmologicalConstant, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    ring
  rwa [hΛ]

/-- The Einstein tensor of anti-de Sitter space plus its cosmological constant times the metric
vanishes. -/
lemma einsteinTensor_add_cosmologicalConstant_mul_metric_eq_zero {p : Option ι → ℝ}
    (hp : 0 < p none) (a b : Option ι) :
    A.einsteinTensor p a b + A.cosmologicalConstant * A.metric p a b = 0 :=
  A.vacuumEinsteinEquation_coordinateMetric p hp a b

/-- Anti-de Sitter space in Poincaré coordinates solves the vacuum Einstein equation exactly when
the cosmological constant is that of anti-de Sitter space. -/
lemma vacuumEinsteinEquation_coordinateMetric_iff (Λ : ℝ) :
    VacuumEinsteinEquation A.coordinateMetric Λ ↔ Λ = A.cosmologicalConstant := by
  refine ⟨fun h => ?_, fun h => h ▸ A.vacuumEinsteinEquation_coordinateMetric⟩
  exact h.unique ⟨fun _ => 1, A.mem_coordinateMetric_domain.mpr one_pos⟩
    A.vacuumEinsteinEquation_coordinateMetric

end PoincareAdS

end GeneralRelativity
