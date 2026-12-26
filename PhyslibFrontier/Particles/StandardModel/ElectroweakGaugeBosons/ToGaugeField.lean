/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.PauliBasis
public import PhyslibFrontier.Particles.StandardModel.ElectroweakCouplings.Basic
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.Basic
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.GaugeField
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
/-!

# The gauge field of the electroweak gauge bosons

## i. Overview

The electroweak gauge bosons `W^1_μ, W^2_μ, W^3_μ` and `B_μ` enter the covariant derivative
multiplied by the gauge couplings `g` and `g'`. Together they give one gauge field `A`, with
values in the gauge algebra `su(3) ⊕ su(2) ⊕ u(1)`. This is
`ElectroweakGaugeBosons.toGaugeField`. At each spacetime point and for each Lorentz index `μ`,
the generator `A_μ` has three parts.

- Its color part is zero. There is no gluon field.
- Its weak isospin part is `g (W^1_μ σ1 + W^2_μ σ2 + W^3_μ σ3) / 2`.
- Its hypercharge part is `g' B_μ`.

The covariant derivative of a field is then `∂_μ - i T_{A_μ}`. Here `T_{A_μ}` is the action of
the generator `A_μ` on that field. This is the covariant derivative
`∂_μ - i g (W^1_μ T_1 + W^2_μ T_2 + W^3_μ T_3) - i g' Y B_μ`. The weak isospin generators of the
field are `T_1, T_2, T_3` and its hypercharge is `Y`.

Lean labels the weak isospin bosons and the Pauli matrices from `0`. The fields `W^1, W^2, W^3`
are `G.weakIsospinBoson 0, G.weakIsospinBoson 1, G.weakIsospinBoson 2`. The field `B` is
`G.hyperchargeBoson`. The Pauli matrices `σ1, σ2, σ3` are
`pauliBasis 0, pauliBasis 1, pauliBasis 2`. The couplings `g` and `g'` are
`c.weakIsospinCoupling` and `c.hyperchargeCoupling`.

## ii. Key results

- `StandardModel.ElectroweakGaugeBosons.toGaugeField` : the gauge field of the electroweak
  gauge bosons, with the gauge couplings.
- `StandardModel.ElectroweakGaugeBosons.val_toGaugeField_apply_snd_fst` : its weak isospin
  part as a `2 × 2` matrix.

## iii. Table of contents

- A. The gauge field
- B. The weak isospin part as a matrix

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the covariant derivative of the Glashow-Weinberg-Salam theory,
  with the gauge bosons and the couplings `g` and `g'`). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.1 (the covariant derivative with the gauge fields `W^a_μ` and `B_μ`, with
  hypercharge normalized as `Q = T_3 + Y / 2`),
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS1>. [ref: djouadi2008_anatomy]
* S. L. Glashow, Partial Symmetries of Weak Interactions, Nucl. Phys. 22 (1961), 579–588 (the
  original proposal of the gauge group `SU(2) × U(1)`),
  <https://doi.org/10.1016/0029-5582(61)90469-2>. [ref: glashow_1961]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.B (the gauge group
  and its four gauge bosons, credited to Glashow),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS2>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace ElectroweakGaugeBosons

open SULieAlgebra PauliMatrix Matrix

/-!

## A. The gauge field

-/

/-- The gauge field of the electroweak gauge bosons `G`, with the gauge couplings `c`. At each
  spacetime point and Lorentz index, its color part is zero. Its weak isospin part is half the
  weak isospin coupling `c.weakIsospinCoupling` times the sum of the weak isospin bosons
  `G.weakIsospinBoson i` times the Pauli matrices `pauliBasis i`. Its hypercharge part is the
  hypercharge coupling `c.hyperchargeCoupling` times the hypercharge boson
  `G.hyperchargeBoson`. -/
def toGaugeField (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) : GaugeField :=
  fun x μ => (0, ∑ i, (c.weakIsospinCoupling * G.weakIsospinBoson i x μ / 2) • pauliBasis i,
    U1LieAlgebra.toReal.symm (c.hyperchargeCoupling * G.hyperchargeBoson x μ))

variable (G : ElectroweakGaugeBosons) (c : ElectroweakCouplings) (x : SpaceTime)
  (μ : Fin 1 ⊕ Fin 3)

/-- At each spacetime point and Lorentz index, the gauge field of the electroweak gauge bosons
  is the generator with no color part, whose weak isospin and hypercharge parts are the gauge
  bosons times their gauge couplings. -/
lemma toGaugeField_apply : G.toGaugeField c x μ =
    (0, ∑ i, (c.weakIsospinCoupling * G.weakIsospinBoson i x μ / 2) • pauliBasis i,
      U1LieAlgebra.toReal.symm (c.hyperchargeCoupling * G.hyperchargeBoson x μ)) := rfl

/-- The gauge field of the electroweak gauge bosons has no color part. It has no gluon
  field. -/
@[simp]
lemma toGaugeField_apply_fst : (G.toGaugeField c x μ).1 = 0 := rfl

/-- The weak isospin part of the gauge field of the electroweak gauge bosons couples each weak
  isospin boson through the weak isospin coupling times half a Pauli matrix. -/
@[simp]
lemma toGaugeField_apply_snd_fst : (G.toGaugeField c x μ).2.1 =
    ∑ i, (c.weakIsospinCoupling * G.weakIsospinBoson i x μ / 2) • pauliBasis i := rfl

/-- The hypercharge part of the gauge field of the electroweak gauge bosons is the hypercharge
  boson times the hypercharge coupling. -/
@[simp]
lemma toReal_toGaugeField_apply_snd_snd : U1LieAlgebra.toReal (G.toGaugeField c x μ).2.2 =
    c.hyperchargeCoupling * G.hyperchargeBoson x μ := rfl

/-!

## B. The weak isospin part as a matrix

The weak isospin part of the gauge field is a hermitian `2 × 2` matrix. The boson `W^3_μ` is on
its diagonal. The bosons `W^1_μ` and `W^2_μ` are off the diagonal, in the complex combinations
`W^1_μ - i W^2_μ` and `W^1_μ + i W^2_μ`. These combinations are proportional to the charged `W`
bosons. The Lean names of the bosons and the couplings are given in the overview.

-/

/-- As a `2 × 2` matrix, the weak isospin part of the gauge field of the electroweak gauge
  bosons has the third weak isospin boson on its diagonal and complex combinations of the
  first two off the diagonal. -/
lemma val_toGaugeField_apply_snd_fst :
    (G.toGaugeField c x μ).2.1.1 = (c.weakIsospinCoupling / 2 : ℂ) •
      !![(G.weakIsospinBoson 2 x μ : ℂ),
          G.weakIsospinBoson 0 x μ - G.weakIsospinBoson 1 x μ * Complex.I;
        G.weakIsospinBoson 0 x μ + G.weakIsospinBoson 1 x μ * Complex.I,
          -(G.weakIsospinBoson 2 x μ : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two] <;>
    ring

end ElectroweakGaugeBosons

end StandardModel
