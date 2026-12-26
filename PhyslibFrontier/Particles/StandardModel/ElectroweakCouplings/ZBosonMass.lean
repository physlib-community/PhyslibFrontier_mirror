/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PhyslibFrontier.Particles.StandardModel.ElectroweakCouplings.WBosonMass
/-!

# The mass of the Z boson

## i. Overview

The Higgs vacuum gives a mass to the `Z` boson. Let `g` be the weak isospin coupling, `g'` the
hypercharge coupling and `v` the vacuum expectation value of the Higgs field. The mass of the
`Z` boson is then `m_Z = √(g² + g'²) v / 2`. This is `ElectroweakCouplings.zBosonMass`. The
reduced Planck constant and the speed of light are set to one.

The mass enters the Lagrangian density only through its square, `m_Z² = (g² + g'²) v² / 4`. No
sign is assumed for `g`, `g'` and `v`. For `v ≥ 0` the mass is not negative.

The `W` boson has mass `m_W = g v / 2`. So `m_W² ≤ m_Z²`, and the two are equal when there is
no hypercharge coupling, `g' = 0`.

In Lean the couplings `g` and `g'` are `c.weakIsospinCoupling` and `c.hyperchargeCoupling`. The
masses `m_Z` and `m_W` are `c.zBosonMass v` and `c.wBosonMass v`.

The Higgs potential fixes `v`. With squared mass parameter `μ² ≥ 0` and quartic coupling
`λ > 0`, its minimum is at `v² = μ² / λ`. The squared mass is then
`m_Z² = (g² + g'²) μ² / (4 λ)`.

## ii. Key results

- `ElectroweakCouplings.zBosonMass` : the mass `√(g² + g'²) v / 2` of the `Z` boson.
- `ElectroweakCouplings.wBosonMass_sq_le_zBosonMass_sq` : the squared mass of the `Z` boson is
  at least that of the `W` boson.
- `ElectroweakCouplings.zBosonMass_vacuumExpectationValue_sq` : the squared mass at the minimum
  of the Higgs potential is `(g² + g'²) μ² / (4 λ)`.

## iii. Table of contents

- A. The mass of the Z boson
- B. Comparison with the mass of the W boson
- C. The mass at the minimum of the Higgs potential

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the mass `m_Z = √(g² + g'²) v / 2` of the `Z` boson).
  [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the mass `M_Z = v √(g_2² + g_1²) / 2`, with the couplings written `g_2`
  and `g_1`), <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>.
  [ref: djouadi2008_anatomy]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.E (the massive `Z`
  boson, credited to Weinberg and Salam), <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS5>.
  [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace ElectroweakCouplings

/-!

## A. The mass of the Z boson

-/

/-- The mass of the `Z` boson, half the vacuum expectation value `v` of the Higgs field times
  the square root of the sum of the squares of the weak isospin coupling and the hypercharge
  coupling. This is the mass in the electroweak theory of Weinberg and Salam. -/
def zBosonMass (c : ElectroweakCouplings) (v : ℝ) : ℝ :=
  √(c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) * v / 2

variable (c : ElectroweakCouplings) (v : ℝ)

/-- The squared mass of the `Z` boson is a quarter of the squared vacuum expectation value `v`
  of the Higgs field, times the sum of the squares of the weak isospin coupling and the
  hypercharge coupling. -/
lemma zBosonMass_sq : c.zBosonMass v ^ 2 =
    (c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) * v ^ 2 / 4 := by
  rw [zBosonMass, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- The mass of the `Z` boson is not negative, when the vacuum expectation value `v` of the
  Higgs field is not negative. -/
lemma zBosonMass_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ c.zBosonMass v := by
  rw [zBosonMass]
  positivity

/-!

## B. Comparison with the mass of the W boson

-/

/-- The squared mass of the `W` boson is at most the squared mass of the `Z` boson, for every
  vacuum expectation value `v` of the Higgs field. -/
lemma wBosonMass_sq_le_zBosonMass_sq : c.wBosonMass v ^ 2 ≤ c.zBosonMass v ^ 2 := by
  rw [wBosonMass_sq, zBosonMass_sq]
  nlinarith [mul_nonneg (sq_nonneg c.hyperchargeCoupling) (sq_nonneg v)]

/-!

## C. The mass at the minimum of the Higgs potential

The vacuum expectation value of the Higgs potential `P` is `v = √(μ² / λ)`. Here `μ²` is the
squared mass parameter and `λ` is the quartic coupling. In Lean these are `P.μ2` and `P.𝓵`, and
`v` is `P.vacuumExpectationValue`. With this `v` the squared mass of the `Z` boson is
`m_Z² = (g² + g'²) μ² / (4 λ)`.

-/

/-- At the minimum of the Higgs potential `P`, with squared mass parameter `P.μ2 ≥ 0` and
  quartic coupling `P.𝓵 > 0`, the squared mass of the `Z` boson is fixed by the two gauge
  couplings and the two parameters of the potential. -/
lemma zBosonMass_vacuumExpectationValue_sq {P : HiggsField.Potential}
    (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) :
    c.zBosonMass P.vacuumExpectationValue ^ 2 =
      (c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2) * P.μ2 / (4 * P.𝓵) := by
  rw [zBosonMass_sq, HiggsField.Potential.vacuumExpectationValue_sq hμ h𝓵]
  field_simp

end ElectroweakCouplings

end StandardModel
