/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import PhyslibFrontier.Particles.StandardModel.ElectroweakCouplings.Basic
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Potential.VacuumExpectationValue
/-!

# The mass of the W boson

## i. Overview

The Higgs vacuum gives a mass to the charged `W` bosons. Let `g` be the weak isospin coupling
and `v` the vacuum expectation value of the Higgs field. The mass of the `W` boson is then
`m_W = g v / 2`. This is `ElectroweakCouplings.wBosonMass`. The reduced Planck constant and the
speed of light are set to one.

The mass enters the Lagrangian density only through its square, `m_W² = g² v² / 4`. No sign is
assumed for `g` and `v`. For `g ≥ 0` and `v ≥ 0` the mass is not negative. It vanishes exactly
when `g = 0` or `v = 0`. So the `W` boson is massless when the vacuum expectation value is zero,
that is when the symmetry is not broken.

In Lean the coupling `g` is `c.weakIsospinCoupling`, and the mass `m_W` is `c.wBosonMass v`.

The Higgs potential fixes `v`. With squared mass parameter `μ² ≥ 0` and quartic coupling
`λ > 0`, its minimum is at `v² = μ² / λ`. The squared mass is then `m_W² = g² μ² / (4 λ)`.

## ii. Key results

- `ElectroweakCouplings.wBosonMass` : the mass `g v / 2` of the `W` boson.
- `ElectroweakCouplings.wBosonMass_eq_zero_iff` : the mass vanishes exactly when
  the coupling or the vacuum expectation value vanishes.
- `ElectroweakCouplings.wBosonMass_vacuumExpectationValue_sq` : the squared mass at the minimum
  of the Higgs potential is `g² μ² / (4 λ)`.

## iii. Table of contents

- A. The mass of the W boson
- B. The mass at the minimum of the Higgs potential

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the mass `m_W = g v / 2` of the `W` boson).
  [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the mass `M_W = v g_2 / 2`, with the coupling written `g_2`),
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>. [ref: djouadi2008_anatomy]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.E (the mass `g v /
  2` of the `W` boson, credited to Weinberg and Salam),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS5>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace ElectroweakCouplings

/-!

## A. The mass of the W boson

-/

/-- The mass of the `W` boson, half the weak isospin coupling times the vacuum expectation
  value `v` of the Higgs field. This is the mass in the electroweak theory of Weinberg and
  Salam. -/
def wBosonMass (c : ElectroweakCouplings) (v : ℝ) : ℝ := c.weakIsospinCoupling * v / 2

variable (c : ElectroweakCouplings) (v : ℝ)

/-- The squared mass of the `W` boson is a quarter of the squared weak isospin coupling times
  the squared vacuum expectation value `v` of the Higgs field. -/
lemma wBosonMass_sq : c.wBosonMass v ^ 2 = c.weakIsospinCoupling ^ 2 * v ^ 2 / 4 := by
  rw [wBosonMass]
  ring

/-- The `W` boson is massless exactly when the weak isospin coupling vanishes or the vacuum
  expectation value `v` of the Higgs field vanishes. -/
lemma wBosonMass_eq_zero_iff : c.wBosonMass v = 0 ↔ c.weakIsospinCoupling = 0 ∨ v = 0 := by
  simp [wBosonMass]

variable {c} {v}

/-- The mass of the `W` boson is not negative, when the weak isospin coupling and the vacuum
  expectation value `v` of the Higgs field are not negative. -/
lemma wBosonMass_nonneg (hc : 0 ≤ c.weakIsospinCoupling) (hv : 0 ≤ v) : 0 ≤ c.wBosonMass v := by
  rw [wBosonMass]
  positivity

/-!

## B. The mass at the minimum of the Higgs potential

The vacuum expectation value of the Higgs potential `P` is `v = √(μ² / λ)`. Here `μ²` is the
squared mass parameter and `λ` is the quartic coupling. In Lean these are `P.μ2` and `P.𝓵`, and
`v` is `P.vacuumExpectationValue`. With this `v` the squared mass of the `W` boson is
`m_W² = g² μ² / (4 λ)`.

-/

/-- At the minimum of the Higgs potential `P`, with squared mass parameter `P.μ2 ≥ 0` and
  quartic coupling `P.𝓵 > 0`, the squared mass of the `W` boson is fixed by the weak isospin
  coupling and the two parameters of the potential. -/
lemma wBosonMass_vacuumExpectationValue_sq (c : ElectroweakCouplings) {P : HiggsField.Potential}
    (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) :
    c.wBosonMass P.vacuumExpectationValue ^ 2 =
      c.weakIsospinCoupling ^ 2 * P.μ2 / (4 * P.𝓵) := by
  rw [wBosonMass_sq, HiggsField.Potential.vacuumExpectationValue_sq hμ h𝓵]
  field_simp

end ElectroweakCouplings

end StandardModel
