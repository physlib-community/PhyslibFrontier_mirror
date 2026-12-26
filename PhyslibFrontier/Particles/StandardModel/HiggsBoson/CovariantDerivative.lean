/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.ChargedWBoson
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.ToGaugeField
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.ZBoson
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.GaugeField
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.GaugeAlgebraRepresentation
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.ToHiggsVec
/-!

# The covariant derivative of the Higgs field

## i. Overview

The Higgs field `Φ` couples to the gauge field `A` through its covariant derivative
`D_μ Φ = ∂_μ Φ - i T_{A_μ} Φ`. Here `T_{A_μ}` is the action
`HiggsVec.gaugeAlgebraRepresentation` of the generator `A_μ` on the Higgs doublet. The gauge
couplings are absorbed into the gauge field, as in `StandardModel.GaugeField`. Written out with
the couplings `g` and `g'`, the covariant derivative is
`D_μ Φ = ∂_μ Φ - i g (W^1_μ σ1 + W^2_μ σ2 + W^3_μ σ3) / 2 Φ - i g' B_μ (1/2) Φ`. The gluon
field does not enter.

A constant Higgs field has `∂_μ Φ = 0`. Its covariant derivative is `-i T_{A_μ} Φ`. The vacuum
is a constant Higgs field. So the covariant derivative of the vacuum comes only from the gauge
field. It is nonzero for the gauge fields that do not leave the vacuum unchanged, and zero for
the others, such as the gluon and photon fields. This is the source of the gauge boson masses.
It is the Higgs mechanism, found in 1964 by Englert and Brout, by Higgs, and by Guralnik, Hagen
and Kibble.

The gauge field built from the electroweak gauge bosons and the couplings `g` and `g'` is
`ElectroweakGaugeBosons.toGaugeField`. For it the covariant derivative is proved to be the
expression with `g` and `g'` above.

For `g ≠ 0`, the covariant derivative `D_μ Φ` of a nonzero vacuum vanishes exactly when the
charged `W` boson `W^+_μ` and the `Z` boson `Z_μ` both vanish. The gauge bosons are then a
photon alone. So the vacuum gives the photon no mass term.

## ii. Key results

- `HiggsField.covariantDerivative` : the covariant derivative of the Higgs field.
- `HiggsField.covariantDerivative_const` : the covariant derivative of a constant Higgs field.
- `HiggsField.norm_covariantDerivative_const` : its norm.
- `HiggsField.covariantDerivative_const_eq_zero_iff` : it vanishes exactly when the generator
  `A_μ` annihilates the value of the Higgs field.
- `HiggsField.covariantDerivative_toGaugeField` : the covariant derivative with the electroweak
  gauge bosons and the couplings `g` and `g'` written out.
- `HiggsField.covariantDerivative_toGaugeField_const_ofReal` : the covariant derivative of the
  vacuum, for the gauge field of the electroweak gauge bosons.
- `HiggsField.covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff` : the covariant
  derivative of the vacuum vanishes exactly when the charged `W` boson and the `Z` boson vanish.

## iii. Table of contents

- A. The covariant derivative
- B. The covariant derivative of a constant Higgs field
- C. The covariant derivative with the electroweak gauge bosons
- D. The gauge bosons that couple to the vacuum

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the covariant derivative of the Higgs doublet).
  [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the covariant derivative of the Higgs doublet, with hypercharge
  normalized as `Q = T₃ + Y / 2`),
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>. [ref: djouadi2008_anatomy]
* F. Englert and R. Brout, Broken Symmetry and the Mass of Gauge Vector Mesons, Phys. Rev. Lett. 13
  (1964), 321–323. The whole letter is on the Higgs mechanism.
  <https://doi.org/10.1103/PhysRevLett.13.321>. [ref: englert_brout_1964]
* P. W. Higgs, Broken Symmetries and the Masses of Gauge Bosons, Phys. Rev. Lett. 13 (1964),
  508–509. The whole letter is on the Higgs mechanism. <https://doi.org/10.1103/PhysRevLett.13.508>.
  [ref: higgs_1964]
* G. S. Guralnik, C. R. Hagen and T. W. B. Kibble, Global Conservation Laws and Massless Particles,
  Phys. Rev. Lett. 13 (1964), 585–587. The whole letter is on the Higgs mechanism.
  <https://doi.org/10.1103/PhysRevLett.13.585>. [ref: guralnik_hagen_kibble_1964]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.D (the Higgs
  mechanism, credited to these three letters),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS4>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace HiggsField

open HiggsVec SpaceTime Matrix PauliMatrix

/-!

## A. The covariant derivative

-/

/-- The covariant derivative `D_μ Φ = ∂_μ Φ - i T_{A_μ} Φ` of the Higgs field `Φ` in the gauge
  field `A`, along the spacetime coordinate `μ`. Here `T_{A_μ}` is the action on the Higgs
  doublet of the generator `A_μ` that the gauge field gives for the Lorentz index `μ`. -/
def covariantDerivative (A : GaugeField) (μ : Fin 1 ⊕ Fin 3) (Φ : HiggsField) :
    SpaceTime → HiggsVec := fun x =>
  ∂_ μ Φ.toHiggsVec x - Complex.I • gaugeAlgebraRepresentation (A x μ) (Φ x)

/-- At the spacetime point `x` and for the Lorentz index `μ`, the covariant derivative of the
  Higgs field `Φ` in the gauge field `A` is `∂_μ Φ - i T_{A_μ} Φ`. Here `T_{A_μ}` is the action
  of the generator `A x μ` on the Higgs doublet. -/
lemma covariantDerivative_apply (A : GaugeField) (μ : Fin 1 ⊕ Fin 3) (Φ : HiggsField)
    (x : SpaceTime) : covariantDerivative A μ Φ x =
      ∂_ μ Φ.toHiggsVec x - Complex.I • gaugeAlgebraRepresentation (A x μ) (Φ x) := rfl

/-- With no gauge field, the covariant derivative of the Higgs field is its ordinary
  derivative. -/
@[simp]
lemma covariantDerivative_zero_gaugeField (μ : Fin 1 ⊕ Fin 3) (Φ : HiggsField) :
    covariantDerivative 0 μ Φ = ∂_ μ Φ.toHiggsVec := by
  funext x
  simp [covariantDerivative_apply]

/-- Adding a gauge field `A'` to the gauge field `A` adds `-i T_{A'_μ} Φ` to the covariant
  derivative of the Higgs field `Φ`. Here `x` is the spacetime point and `μ` is the Lorentz
  index. The map `T_{A'_μ}` is the action of the generator `A' x μ` on the Higgs doublet. -/
lemma covariantDerivative_add_gaugeField (A A' : GaugeField) (μ : Fin 1 ⊕ Fin 3)
    (Φ : HiggsField) (x : SpaceTime) : covariantDerivative (A + A') μ Φ x =
      covariantDerivative A μ Φ x - Complex.I • gaugeAlgebraRepresentation (A' x μ) (Φ x) := by
  simp [covariantDerivative_apply, smul_add, sub_sub]

/-- The covariant derivative of a sum of two Higgs fields is the sum of their covariant
  derivatives. -/
lemma covariantDerivative_add (A : GaugeField) (μ : Fin 1 ⊕ Fin 3) (Φ Ψ : HiggsField) :
    covariantDerivative A μ (Φ + Ψ) = covariantDerivative A μ Φ + covariantDerivative A μ Ψ := by
  funext x
  rw [covariantDerivative_apply, toHiggsVec_add, SpaceTime.deriv_add μ Φ.toHiggsVec Ψ.toHiggsVec
    (Φ.contDiff.differentiable (by simp)) (Ψ.contDiff.differentiable (by simp))]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, map_add, smul_add, covariantDerivative_apply]
  abel

/-!

## B. The covariant derivative of a constant Higgs field

A constant Higgs field has no ordinary derivative. Its covariant derivative comes only from the
gauge field. The vacuum is a constant Higgs field.

-/

/-- The covariant derivative of the constant Higgs field with value `φ` is `-i T_{A_μ} φ`. Here
  `x` is the spacetime point and `μ` is the Lorentz index. The map `T_{A_μ}` is the action of
  the generator `A x μ` of the gauge field `A` on the Higgs doublet. -/
lemma covariantDerivative_const (A : GaugeField) (μ : Fin 1 ⊕ Fin 3) (φ : HiggsVec)
    (x : SpaceTime) : covariantDerivative A μ (const φ) x =
      -(Complex.I • gaugeAlgebraRepresentation (A x μ) φ) := by
  rw [covariantDerivative_apply, toHiggsVec_const, SpaceTime.deriv_const]
  simp

/-- The covariant derivative of the constant Higgs field with value `φ` has the norm of
  `T_{A_μ} φ`. Here `x` is the spacetime point and `μ` is the Lorentz index. The map `T_{A_μ}`
  is the action of the generator `A x μ` of the gauge field `A` on the Higgs doublet. -/
lemma norm_covariantDerivative_const (A : GaugeField) (μ : Fin 1 ⊕ Fin 3) (φ : HiggsVec)
    (x : SpaceTime) : ‖covariantDerivative A μ (const φ) x‖ =
      ‖gaugeAlgebraRepresentation (A x μ) φ‖ := by
  rw [covariantDerivative_const, norm_neg, norm_smul, Complex.norm_I, one_mul]

/-- The covariant derivative of the constant Higgs field with value `φ` vanishes exactly when
  the generator `A x μ` annihilates `φ`. This is the generator that the gauge field `A` gives
  at the spacetime point `x` for the Lorentz index `μ`. -/
lemma covariantDerivative_const_eq_zero_iff (A : GaugeField) (μ : Fin 1 ⊕ Fin 3) (φ : HiggsVec)
    (x : SpaceTime) : covariantDerivative A μ (const φ) x = 0 ↔
      gaugeAlgebraRepresentation (A x μ) φ = 0 := by
  rw [← norm_eq_zero, norm_covariantDerivative_const, norm_eq_zero]

/-!

## C. The covariant derivative with the electroweak gauge bosons

The electroweak gauge bosons `G` and the gauge couplings `c` give the gauge field
`G.toGaugeField c`. For it the covariant derivative of the Higgs field is
`D_μ Φ = ∂_μ Φ - i g (W^1_μ σ1 + W^2_μ σ2 + W^3_μ σ3) / 2 Φ - i g' (B_μ / 2) Φ`. In Lean the
couplings `g` and `g'` are `c.weakIsospinCoupling` and `c.hyperchargeCoupling`. At the
spacetime point `x` and for the Lorentz index `μ`, the bosons `W^1_μ, W^2_μ, W^3_μ` are
`G.weakIsospinBoson 0 x μ`, `G.weakIsospinBoson 1 x μ` and `G.weakIsospinBoson 2 x μ`. The
boson `B_μ` is `G.hyperchargeBoson x μ`. The Pauli matrices `σ1, σ2, σ3` are
`σ (Sum.inr 0), σ (Sum.inr 1), σ (Sum.inr 2)`. The imaginary unit `i` is `Complex.I`.

-/

/-- For the gauge field of the electroweak gauge bosons `G` with couplings `c`, the covariant
  derivative of the Higgs field is its ordinary derivative minus the weak isospin and
  hypercharge terms, each with its own gauge coupling. -/
lemma covariantDerivative_toGaugeField (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings)
    (μ : Fin 1 ⊕ Fin 3) (Φ : HiggsField) (x : SpaceTime) :
    covariantDerivative (G.toGaugeField c) μ Φ x = ∂_ μ Φ.toHiggsVec x -
      (Complex.I * c.weakIsospinCoupling) •
        ∑ i, (G.weakIsospinBoson i x μ / 2 : ℂ) • toEuclideanLin (σ (Sum.inr i)) (Φ x) -
      (Complex.I * c.hyperchargeCoupling) • (G.hyperchargeBoson x μ / 2 : ℂ) • Φ x := by
  rw [covariantDerivative_apply, G.toGaugeField_apply,
    gaugeAlgebraRepresentation_sum_pauliBasis_apply, smul_add, sub_add_eq_sub_sub]
  simp only [Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- On the constant Higgs field with value `ofReal r`, whose lower component is `√r`, the
  covariant derivative comes only from the electroweak gauge bosons `G` with couplings `c`. -/
lemma covariantDerivative_toGaugeField_const_ofReal (G : ElectroweakGaugeBosons)
    (c : ElectroweakCouplings) (μ : Fin 1 ⊕ Fin 3) (r : ℝ) (x : SpaceTime) :
    covariantDerivative (G.toGaugeField c) μ (const (ofReal r)) x = -(Complex.I •
      !₂[c.weakIsospinCoupling *
          (G.weakIsospinBoson 0 x μ - G.weakIsospinBoson 1 x μ * Complex.I) / 2 * Real.sqrt r,
        (c.hyperchargeCoupling * G.hyperchargeBoson x μ -
          c.weakIsospinCoupling * G.weakIsospinBoson 2 x μ) / 2 * Real.sqrt r]) := by
  rw [covariantDerivative_const, G.toGaugeField_apply,
    gaugeAlgebraRepresentation_sum_pauliBasis_ofReal]
  push_cast
  rw [mul_sub, mul_assoc]

/-!

## D. The gauge bosons that couple to the vacuum

The covariant derivative of the vacuum `(0, √r)` has the two entries of section C. The first is
proportional to `g W^+_μ`, with the charged `W` boson `W^+_μ = (W^1_μ - W^2_μ * Complex.I) / √2`.
The second is proportional to `g W^3_μ - g' B_μ`, that is to the `Z` boson
`Z_μ = (g W^3_μ - g' B_μ) / √(g² + g'²)`. In Lean these fields are `G.chargedWBoson` and
`G.zBoson c`. The photon, the combination of `W^3_μ` and `B_μ` orthogonal to `Z_μ`, is in
neither entry. In Lean it is `G.photon c`, in the file `ElectroweakGaugeBosons/Photon.lean`.

-/

/-- With a nonzero weak isospin coupling, the covariant derivative of the vacuum with lower
  component `√r`, for `r > 0`, vanishes exactly when the charged `W` boson and the `Z` boson
  vanish. -/
lemma covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff (G : ElectroweakGaugeBosons)
    {c : ElectroweakCouplings} (hc : c.weakIsospinCoupling ≠ 0) (μ : Fin 1 ⊕ Fin 3) {r : ℝ}
    (hr : 0 < r) (x : SpaceTime) :
    covariantDerivative (G.toGaugeField c) μ (const (ofReal r)) x = 0 ↔
      G.chargedWBoson x μ = 0 ∧ G.zBoson c x μ = 0 := by
  have hs : (Real.sqrt r : ℂ) ≠ 0 := by simp [Real.sqrt_ne_zero'.mpr hr]
  have hg : (c.weakIsospinCoupling : ℂ) ≠ 0 := by simpa using hc
  rw [covariantDerivative_toGaugeField_const_ofReal, neg_eq_zero,
    smul_eq_zero_iff_right Complex.I_ne_zero, WithLp.toLp_eq_zero, Matrix.cons_eq_zero_iff,
    Matrix.cons_eq_zero_iff, and_iff_left (Subsingleton.elim _ _), G.chargedWBoson_apply,
    G.zBoson_eq_zero_iff x μ (by positivity)]
  refine and_congr (by simp [hs, hg]) ?_
  rw [mul_eq_zero, or_iff_left hs, div_eq_zero_iff, or_iff_left two_ne_zero, sub_eq_zero, eq_comm]
  norm_cast

end HiggsField

end StandardModel
