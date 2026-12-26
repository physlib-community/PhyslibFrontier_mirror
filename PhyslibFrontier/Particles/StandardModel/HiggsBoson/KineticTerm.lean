/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import PhyslibFrontier.Particles.StandardModel.ElectroweakCouplings.ZBosonMass
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.ChargedWBoson
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.ZBoson
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.CovariantDerivative
/-!

# The kinetic term of the Higgs field

## i. Overview

The kinetic term of the Higgs field `Φ` in the Lagrangian density is `(D_μ Φ)† (D^μ Φ)`. Here
`D_μ Φ` is the covariant derivative `HiggsField.covariantDerivative` in the gauge field `A`.
The Minkowski metric `η` is diagonal, with signature `(+, -, -, -)`. So the kinetic term is the
sum over `μ` of `η μ μ * ‖D_μ Φ‖²`.

On a constant Higgs field with value `φ`, the kinetic term is the sum over `μ` of
`η μ μ * ‖T_{A_μ} φ‖²`. Here `T_{A_μ}` is the action of the generator `A_μ` on the Higgs
doublet. This expression is quadratic in the gauge field and has no derivatives. It is a mass
term for the gauge bosons.

On the vacuum `(0, √(v² / 2))`, with vacuum expectation value `v`, this mass term is computed
explicitly. Let the generator `A_μ` have weak isospin part `∑ i, (w μ i / 2) • pauliBasis i`
and hypercharge part `y μ`. Then the kinetic term is `v² / 8` times the sum over `μ` of
`η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2)`. With the gauge couplings `g` and `g'`
written out, `w μ 0 = g W^1_μ`, `w μ 1 = g W^2_μ`, `w μ 2 = g W^3_μ` and `y μ = g' B_μ`. Lean
labels the Pauli matrices `σ1, σ2, σ3` from `0`, as `pauliBasis 0, pauliBasis 1, pauliBasis 2`.
The mass term is then
`v² / 8 * (g² W^1_μ W^{1 μ} + g² W^2_μ W^{2 μ} + (g W^3_μ - g' B_μ) (g W^{3 μ} - g' B^μ))`.
This is proved for the gauge field `ElectroweakGaugeBosons.toGaugeField`, which is built from
the electroweak gauge bosons and the couplings.

A real vector field `V_μ` of mass `m` has the mass term `m² / 2 * V_μ V^μ`. With no hypercharge
coupling, `g' = 0`, each of `W^1_μ, W^2_μ, W^3_μ` has this mass term with `m = g v / 2`. In Lean
this mass is `ElectroweakCouplings.wBosonMass`.

For every `g` and `g'`, the mass term is diagonal in the charged `W` boson `W^+_μ` and the `Z`
boson `Z_μ`. These are `ElectroweakGaugeBosons.chargedWBoson` and
`ElectroweakGaugeBosons.zBoson`. The mass term is `m_W² W^+_μ W^{- μ} + m_Z² / 2 * Z_μ Z^μ`,
with the masses `m_W = g v / 2` and `m_Z = √(g² + g'²) v / 2`. So the vacuum expectation value
and the gauge couplings fix the masses of the `W` and `Z` bosons. The photon has no mass term.
This is the Higgs mechanism. It was found in 1964 by Englert and Brout, by Higgs, and by Guralnik,
Hagen and Kibble. Weinberg and Salam used it in the electroweak theory.

## ii. Key results

- `HiggsField.kineticTerm` : the kinetic term of the Higgs field.
- `HiggsField.kineticTerm_const` : on a constant Higgs field, the kinetic term is a mass term
  for the gauge field.
- `HiggsField.kineticTerm_const_ofReal_sq_div_two` : the mass term on the vacuum.
- `HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two` : the mass term of the
  electroweak gauge bosons on the vacuum, with the couplings `g` and `g'`.
- `HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero` :
  with `g' = 0`, each weak isospin boson has mass `g v / 2`.
- `HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_eq_chargedWBoson_add_zBoson` :
  the mass term on the vacuum is that of a charged `W` boson of mass `g v / 2` and a `Z` boson
  of mass `√(g² + g'²) v / 2`.

## iii. Table of contents

- A. The kinetic term
- B. The kinetic term of a constant Higgs field
- C. The mass term of the electroweak gauge bosons
- D. The masses of the W and Z bosons

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the kinetic term of the Higgs doublet on the vacuum, and the
  gauge boson mass terms). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the term `|D_μ Φ|²` on the vacuum, the bilinear terms in the gauge
  fields, written there `M_W² W^+_μ W^{- μ} + M_Z² / 2 * Z_μ Z^μ`, and the masses `M_W` and
  `M_Z`), <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>.
  [ref: djouadi2008_anatomy]
* F. Englert and R. Brout, Broken Symmetry and the Mass of Gauge Vector Mesons, Phys. Rev. Lett. 13
  (1964), 321–323. The whole letter is on the Higgs mechanism.
  <https://doi.org/10.1103/PhysRevLett.13.321>. [ref: englert_brout_1964]
* P. W. Higgs, Broken Symmetries and the Masses of Gauge Bosons, Phys. Rev. Lett. 13 (1964),
  508–509. The whole letter is on the Higgs mechanism. <https://doi.org/10.1103/PhysRevLett.13.508>.
  [ref: higgs_1964]
* G. S. Guralnik, C. R. Hagen and T. W. B. Kibble, Global Conservation Laws and Massless Particles,
  Phys. Rev. Lett. 13 (1964), 585–587. The whole letter is on the Higgs mechanism.
  <https://doi.org/10.1103/PhysRevLett.13.585>. [ref: guralnik_hagen_kibble_1964]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.D (the Higgs
  mechanism, credited to the three 1964 letters),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS4>, and Section III.E (the masses of the `W`
  and `Z` bosons, credited to Weinberg and Salam),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS5>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace HiggsField

open HiggsVec SULieAlgebra minkowskiMatrix

/-!

## A. The kinetic term

-/

/-- The kinetic term `(D_μ Φ)† (D^μ Φ)` of the Higgs field `Φ` in the gauge field `A`. It is the
  sum over the Lorentz index `μ` of `η μ μ * ‖D_μ Φ‖²`. Here `η` is the Minkowski metric and
  `D_μ Φ` is the covariant derivative. -/
def kineticTerm (A : GaugeField) (Φ : HiggsField) : SpaceTime → ℝ := fun x =>
  ∑ μ, η μ μ * ‖covariantDerivative A μ Φ x‖ ^ 2

/-- At the spacetime point `x`, the kinetic term of the Higgs field `Φ` in the gauge field `A`
  is the sum over the Lorentz index `μ` of `η μ μ * ‖D_μ Φ‖²`. Here `η` is the Minkowski metric
  and `D_μ Φ` is the covariant derivative. -/
lemma kineticTerm_apply (A : GaugeField) (Φ : HiggsField) (x : SpaceTime) :
    kineticTerm A Φ x = ∑ μ, η μ μ * ‖covariantDerivative A μ Φ x‖ ^ 2 := rfl

/-- The kinetic term of the Higgs field is the squared norm of its covariant derivative in
  time, minus the squared norms of its covariant derivatives in the three space directions
  `i`. -/
lemma kineticTerm_eq_time_sub_space (A : GaugeField) (Φ : HiggsField) (x : SpaceTime) :
    kineticTerm A Φ x = ‖covariantDerivative A (Sum.inl 0) Φ x‖ ^ 2 -
      ∑ i, ‖covariantDerivative A (Sum.inr i) Φ x‖ ^ 2 := by
  simp [kineticTerm_apply, Fintype.sum_sum_type, inl_0_inl_0, inr_i_inr_i, sub_eq_add_neg]

/-!

## B. The kinetic term of a constant Higgs field

-/

/-- At the spacetime point `x`, the kinetic term of the constant Higgs field with value `φ` is
  the sum over the Lorentz index `μ` of `η μ μ * ‖T_{A_μ} φ‖²`. Here `η` is the Minkowski
  metric. The map `T_{A_μ}` is the action of the generator `A x μ` of the gauge field `A` on
  the Higgs doublet. This is a mass term for the gauge field. -/
lemma kineticTerm_const (A : GaugeField) (φ : HiggsVec) (x : SpaceTime) :
    kineticTerm A (const φ) x = ∑ μ, η μ μ * ‖gaugeAlgebraRepresentation (A x μ) φ‖ ^ 2 := by
  simp only [kineticTerm_apply, norm_covariantDerivative_const]

/-- The kinetic term on the vacuum is a mass term for the gauge field `A`. The vacuum is the
  constant Higgs field with value `ofReal (v ^ 2 / 2)`, where `v` is the vacuum expectation
  value. At the spacetime point `x` and for each Lorentz index `μ`, let the generator `A x μ`
  have color part `X μ`, weak isospin part `∑ i, (w μ i / 2) • pauliBasis i` and hypercharge
  part `y μ`. Then the kinetic term at `x` is `v ^ 2 / 8` times the sum over `μ` of
  `η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2)`. Here `η` is the Minkowski metric. -/
lemma kineticTerm_const_ofReal_sq_div_two (A : GaugeField) (v : ℝ) (x : SpaceTime)
    {X : Fin 1 ⊕ Fin 3 → SULieAlgebra 3 ℂ} {w : Fin 1 ⊕ Fin 3 → Fin 3 → ℝ}
    {y : Fin 1 ⊕ Fin 3 → ℝ}
    (hA : ∀ μ, A x μ = (X μ, ∑ i, (w μ i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm (y μ))) :
    kineticTerm A (const (ofReal (v ^ 2 / 2))) x =
      v ^ 2 / 8 * ∑ μ, η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2) := by
  rw [kineticTerm_const, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hA, norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two]
  ring

/-!

## C. The mass term of the electroweak gauge bosons

The electroweak gauge bosons `G` and the gauge couplings `c` give the gauge field
`G.toGaugeField c`. For it the kinetic term on the vacuum shows the couplings `g` and `g'`. In
Lean these are `c.weakIsospinCoupling` and `c.hyperchargeCoupling`. At the spacetime point `x`
and for the Lorentz index `μ`, the bosons `W^1_μ, W^2_μ, W^3_μ` are `G.weakIsospinBoson 0 x μ`,
`G.weakIsospinBoson 1 x μ` and `G.weakIsospinBoson 2 x μ`. The boson `B_μ` is
`G.hyperchargeBoson x μ`.

The kinetic term on the vacuum is a mass term for `W^1_μ`, `W^2_μ` and the combination
`g W^3_μ - g' B_μ`. The orthogonal combination `g' W^3_μ + g B_μ` does not appear in it.

-/

/-- The Higgs vacuum `ofReal (v ^ 2 / 2)`, with vacuum expectation value `v`, gives a mass term
  to the first two weak isospin bosons, and to one combination of the third weak isospin boson
  and the hypercharge boson, weighted by their gauge couplings. -/
lemma kineticTerm_toGaugeField_const_ofReal_sq_div_two (G : ElectroweakGaugeBosons)
    (c : ElectroweakCouplings) (v : ℝ) (x : SpaceTime) :
    kineticTerm (G.toGaugeField c) (const (ofReal (v ^ 2 / 2))) x =
      v ^ 2 / 8 * ∑ μ, η μ μ * (c.weakIsospinCoupling ^ 2 * G.weakIsospinBoson 0 x μ ^ 2 +
        c.weakIsospinCoupling ^ 2 * G.weakIsospinBoson 1 x μ ^ 2 +
        (c.weakIsospinCoupling * G.weakIsospinBoson 2 x μ -
          c.hyperchargeCoupling * G.hyperchargeBoson x μ) ^ 2) := by
  rw [kineticTerm_const_ofReal_sq_div_two (G.toGaugeField c) v x (G.toGaugeField_apply c x)]
  simp only [mul_pow]

/-- With no hypercharge coupling, `c.hyperchargeCoupling = 0`, the Higgs vacuum
  `ofReal (v ^ 2 / 2)`, with vacuum expectation value `v`, gives each of the three weak isospin
  bosons `G.weakIsospinBoson 0`, `G.weakIsospinBoson 1` and `G.weakIsospinBoson 2` the mass term
  of a real vector field of mass `c.wBosonMass v`. -/
lemma kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero
    (G : ElectroweakGaugeBosons) {c : ElectroweakCouplings} (hc : c.hyperchargeCoupling = 0)
    (v : ℝ) (x : SpaceTime) :
    kineticTerm (G.toGaugeField c) (const (ofReal (v ^ 2 / 2))) x =
      c.wBosonMass v ^ 2 / 2 * ∑ μ, η μ μ * (G.weakIsospinBoson 0 x μ ^ 2 +
        G.weakIsospinBoson 1 x μ ^ 2 + G.weakIsospinBoson 2 x μ ^ 2) := by
  rw [kineticTerm_toGaugeField_const_ofReal_sq_div_two, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hc, c.wBosonMass_sq]
  ring

/-!

## D. The masses of the W and Z bosons

The mass term of section C is diagonal in the charged `W` boson `W^+_μ` and the `Z` boson
`Z_μ`. In Lean these are `G.chargedWBoson` and `G.zBoson c`. The kinetic term on the vacuum is
`m_W² W^+_μ W^{- μ} + m_Z² / 2 * Z_μ Z^μ`. Here `W^-_μ` is the complex conjugate of `W^+_μ`, so
`W^+_μ W^{- μ}` is the sum over `μ` of `η μ μ * ‖W^+_μ‖²`. The masses are `m_W = g v / 2` and
`m_Z = √(g² + g'²) v / 2`. In Lean these are `c.wBosonMass v` and `c.zBosonMass v`.

A complex vector field of mass `m` has the mass term `m² W^+_μ W^{- μ}`. A real vector field of
mass `m` has the mass term `m² / 2 * Z_μ Z^μ`. So the charged `W` boson has mass `m_W` and the
`Z` boson has mass `m_Z`. No other combination of the gauge bosons appears. The combination of
`W^3_μ` and `B_μ` orthogonal to `Z_μ`, the photon, has no mass term.

-/

/-- The Higgs vacuum `ofReal (v ^ 2 / 2)`, with vacuum expectation value `v`, gives the charged
  `W` boson `G.chargedWBoson` the mass term of a complex vector field of mass `c.wBosonMass v`,
  and the `Z` boson `G.zBoson c` the mass term of a real vector field of mass
  `c.zBosonMass v`. -/
lemma kineticTerm_toGaugeField_const_ofReal_sq_div_two_eq_chargedWBoson_add_zBoson
    (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) (v : ℝ) (x : SpaceTime) :
    kineticTerm (G.toGaugeField c) (const (ofReal (v ^ 2 / 2))) x =
      c.wBosonMass v ^ 2 * ∑ μ, η μ μ * ‖G.chargedWBoson x μ‖ ^ 2 +
        c.zBosonMass v ^ 2 / 2 * ∑ μ, η μ μ * G.zBoson c x μ ^ 2 := by
  rw [kineticTerm_toGaugeField_const_ofReal_sq_div_two, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [G.norm_chargedWBoson_sq, c.wBosonMass_sq, c.zBosonMass_sq]
  linear_combination (-(v ^ 2 / 8 * η μ μ)) *
    G.weakIsospinCoupling_sq_add_hyperchargeCoupling_sq_mul_zBoson_sq c x μ

end HiggsField

end StandardModel
