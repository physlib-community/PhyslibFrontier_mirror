/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhyslibFrontier.Relativity.General.PoincareAdS.LaplaceBeltrami
/-!

# The mass of a scalar field in anti-de Sitter space

## i. Overview

In the anti-de Sitter / conformal field theory correspondence, a scalar field of mass `m` in
anti-de Sitter space describes an operator of the boundary theory. Towards the boundary the field
behaves as a power `φ ∼ z^Δ` of the Poincaré coordinate `z`, which tends to zero there. The power
`Δ` is the scaling dimension. It fixes the dimension of the operator.

The Klein–Gordon equation `(□ - m²) φ = 0` relates the two. The Laplace–Beltrami operator `□`
multiplies the field `z^Δ` by `Δ (Δ - d) / L²`. Here `d` is the number of coordinates along the
boundary and `L` is the anti-de Sitter radius. The squared mass of a field with scaling dimension
`Δ` is therefore `m² = Δ (Δ - d) / L²`. The scaling dimensions `Δ` and `d - Δ` give the same mass.

## ii. Key results

- `PoincareAdS.scalarMassSquared` : the squared mass `Δ (Δ - d) / L²` of a scalar field with
  scaling dimension `Δ`.
- `PoincareAdS.scalarMassSquared_sub` : the scaling dimensions `Δ` and `d - Δ` give the same mass.
- `PoincareAdS.laplaceBeltrami_rpow` : the field `z^Δ` is an eigenfunction of the Laplace–Beltrami
  operator.

## iii. Table of contents

- A. The squared mass
- B. The Laplace–Beltrami operator on a power of the Poincaré coordinate

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 4.1, equations
  (4.36) to (4.38), the relation between the mass and the scaling dimension,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S4.SS1>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

open scoped Topology

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The squared mass

-/

/-- The squared mass `m² = Δ (Δ - d) / L²` of a scalar field in anti-de Sitter space with scaling
dimension `Δ`, where `d` is the number of boundary coordinates and `L` is the anti-de Sitter
radius. -/
noncomputable def scalarMassSquared (Δ : ℝ) : ℝ :=
  Δ * (Δ - Fintype.card ι) / A.radius ^ 2

omit [DecidableEq ι] in
/-- The squared mass of a scalar field in anti-de Sitter space, in units of the anti-de Sitter
radius, is the scaling dimension times its excess over the number of boundary coordinates. -/
lemma scalarMassSquared_mul_radius_sq (Δ : ℝ) :
    A.scalarMassSquared Δ * A.radius ^ 2 = Δ * (Δ - Fintype.card ι) := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  rw [scalarMassSquared]
  field_simp

omit [DecidableEq ι] in
lemma eq_scalarMassSquared_iff (massSq Δ : ℝ) :
    massSq = A.scalarMassSquared Δ ↔ Δ * (Δ - Fintype.card ι) = massSq * A.radius ^ 2 := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  rw [scalarMassSquared, eq_div_iff (pow_ne_zero 2 hL), eq_comm]

omit [DecidableEq ι] in
/-- In anti-de Sitter space a scaling dimension and its difference from the number of boundary
coordinates belong to scalar fields of the same mass. -/
lemma scalarMassSquared_sub (Δ : ℝ) :
    A.scalarMassSquared (Fintype.card ι - Δ) = A.scalarMassSquared Δ := by
  simp only [scalarMassSquared]
  ring

/-!

## B. The Laplace–Beltrami operator on a power of the Poincaré coordinate

-/

/-- The Laplace–Beltrami operator of anti-de Sitter space multiplies the scalar field `z^Δ`, a power
of the Poincaré coordinate `z`, by the squared mass of a scalar field with scaling dimension `Δ`. -/
lemma laplaceBeltrami_rpow {p : Option ι → ℝ} (hp : 0 < p none) (Δ : ℝ) :
    A.laplaceBeltrami (fun q => q none ^ Δ) p = A.scalarMassSquared Δ * p none ^ Δ := by
  have hz : p none ≠ 0 := hp.ne'
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  have hf : ∀ᶠ y in 𝓝 (p none), HasDerivAt (fun y : ℝ => y ^ Δ) (Δ * y ^ (Δ - 1)) y := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    exact Real.hasDerivAt_rpow_const (Or.inl hy)
  have hf' : HasDerivAt (fun y : ℝ => Δ * y ^ (Δ - 1))
      (Δ * ((Δ - 1) * p none ^ (Δ - 1 - 1))) (p none) :=
    (Real.hasDerivAt_rpow_const (Or.inl hz)).const_mul Δ
  rw [A.laplaceBeltrami_of_hasDerivAt hp hf hf', scalarMassSquared]
  simp only [Real.rpow_sub_one hz]
  field_simp
  ring

end PoincareAdS

end GeneralRelativity
