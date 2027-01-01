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

A field that depends on all the coordinates behaves towards the boundary as `z^Δ ψ`, with `ψ`
regular at the boundary. On such a field the Laplace–Beltrami operator gives
`z^Δ (Δ (Δ - d) / L² ψ + (2Δ - d + 1) z/L² ∂_z ψ + z²/L² η^ab ∂_a ∂_b ψ)`. The terms with
derivatives of `ψ` carry extra powers of `z`. They drop out at the boundary. The Klein–Gordon
operator `□ - m²` therefore multiplies such a field by `Δ (Δ - d) / L² - m²` at leading order
towards the boundary.

## ii. Key results

- `PoincareAdS.scalarMassSquared` : the squared mass `Δ (Δ - d) / L²` of a scalar field with
  scaling dimension `Δ`.
- `PoincareAdS.scalarMassSquared_sub` : the scaling dimensions `Δ` and `d - Δ` give the same mass.
- `PoincareAdS.laplaceBeltrami_rpow` : the field `z^Δ` is an eigenfunction of the Laplace–Beltrami
  operator.
- `PoincareAdS.laplaceBeltrami_rpow_mul` : the Laplace–Beltrami operator on the field `z^Δ ψ`.
- `PoincareAdS.tendsto_laplaceBeltrami_rpow_mul_sub_div` : the Klein–Gordon operator on the field
  `z^Δ ψ` at leading order towards the boundary.

## iii. Table of contents

- A. The squared mass
- B. The Laplace–Beltrami operator on a power of the Poincaré coordinate
- C. The Klein–Gordon operator towards the boundary

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 4.1, equations
  (4.36) to (4.38), the relation between the mass and the scaling dimension,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S4.SS1>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

open Filter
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

/-- The Laplace–Beltrami operator of anti-de Sitter space acts on the scalar field `z^Δ ψ`, a power
of the Poincaré coordinate `z` times a scalar field `ψ`, as multiplication by the squared mass of a
scalar field with scaling dimension `Δ`, up to terms in which derivatives of `ψ` come with extra
powers of `z`. -/
lemma laplaceBeltrami_rpow_mul {p : Option ι → ℝ} (hp : 0 < p none) (Δ : ℝ)
    {ψ : (Option ι → ℝ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ p) :
    A.laplaceBeltrami (fun q => q none ^ Δ * ψ q) p =
      p none ^ Δ * (A.scalarMassSquared Δ * ψ p +
        (2 * Δ - Fintype.card ι + 1) * p none / A.radius ^ 2 * partialDerivative none ψ p +
        p none ^ 2 / A.radius ^ 2 *
          ∑ a, A.flatMetricSign a * partialDerivative a (partialDerivative a ψ) p) := by
  have hz : p none ≠ 0 := hp.ne'
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  have hpow : ContDiffAt ℝ 2 (fun q : Option ι → ℝ => q none ^ Δ) p :=
    (contDiffAt_apply ℝ (fun _ => ℝ) none p).rpow_const_of_ne hz
  have hd (a : Option ι) : partialDerivative a (fun q : Option ι → ℝ => q none ^ Δ) p =
      if a = none then Δ * p none ^ (Δ - 1) else 0 :=
    partialDerivative_of_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hz)) a
  rw [A.laplaceBeltrami_mul hpow hψ, A.laplaceBeltrami_rpow hp, A.laplaceBeltrami_eq hp ψ]
  simp only [hd, Fintype.sum_option, Real.rpow_sub_one hz]
  simp only [flatMetricSign_none, one_mul, flatMetricSign_some, ↓reduceIte, reduceCtorEq,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  field_simp
  ring

/-!

## C. The Klein–Gordon operator towards the boundary

-/

/-- Towards a point of the conformal boundary of anti-de Sitter space, the Klein–Gordon operator
multiplies the scalar field `z^Δ ψ`, with `ψ` regular at that point, by the squared mass of a scalar
field with scaling dimension `Δ` minus the squared mass in the operator, at leading order in the
Poincaré coordinate `z`. -/
lemma tendsto_laplaceBeltrami_rpow_mul_sub_div {p : Option ι → ℝ} (hp : p none = 0)
    {ψ : (Option ι → ℝ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ p) (massSq Δ : ℝ) :
    Tendsto (fun q => (A.laplaceBeltrami (fun q => q none ^ Δ * ψ q) q -
        massSq * (q none ^ Δ * ψ q)) / q none ^ Δ)
      (𝓝[A.coordinateMetric.domain] p) (𝓝 ((A.scalarMassSquared Δ - massSq) * ψ p)) := by
  have hz : ContinuousAt (fun q : Option ι → ℝ => q none) p := (continuous_apply none).continuousAt
  have h1 : ContinuousAt (partialDerivative none ψ) p :=
    (hψ.partialDerivative (m := 1) (by norm_num) none).continuousAt
  have h2 (a : Option ι) : ContinuousAt (partialDerivative a (partialDerivative a ψ)) p :=
    ((hψ.partialDerivative (m := 1) (by norm_num) a).partialDerivative (m := 0)
      (by norm_num) a).continuousAt
  have hcont : ContinuousAt (fun q => (A.scalarMassSquared Δ - massSq) * ψ q +
      (2 * Δ - Fintype.card ι + 1) * q none / A.radius ^ 2 * partialDerivative none ψ q +
      q none ^ 2 / A.radius ^ 2 *
        ∑ a, A.flatMetricSign a * partialDerivative a (partialDerivative a ψ) q) p :=
    ((hψ.continuousAt.const_mul _).add (((hz.const_mul _).div_const _).mul h1)).add
      (((hz.pow 2).div_const _).mul (tendsto_finsetSum _ fun a _ => (h2 a).const_mul _))
  have hlim := hcont.tendsto
  simp only [hp, mul_zero, zero_div, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hψ.eventually (by simp)),
    self_mem_nhdsWithin] with q hq hq0
  have hqpos : 0 < q none := A.mem_coordinateMetric_domain.mp hq0
  have hpow : q none ^ Δ ≠ 0 := (Real.rpow_pos_of_pos hqpos Δ).ne'
  rw [A.laplaceBeltrami_rpow_mul hqpos Δ hq]
  field_simp
  ring

end PoincareAdS

end GeneralRelativity
