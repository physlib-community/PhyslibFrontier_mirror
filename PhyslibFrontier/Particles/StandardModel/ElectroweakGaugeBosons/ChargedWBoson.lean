/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import PhyslibFrontier.Particles.StandardModel.ElectroweakGaugeBosons.Basic
/-!

# The charged W boson

## i. Overview

The weak isospin bosons `W^1_μ` and `W^2_μ` combine into one complex vector field, the charged
`W` boson `W^+_μ = (W^1_μ - i W^2_μ) / √2`. This is `ElectroweakGaugeBosons.chargedWBoson`. Its
complex conjugate is the field `W^-_μ = (W^1_μ + i W^2_μ) / √2`. The two fields have electric
charges `+1` and `-1`, and they are the fields of definite mass once the Higgs vacuum breaks the
symmetry.

The real and imaginary parts of `W^+_μ` give back `W^1_μ` and `W^2_μ`. The product
`W^+_μ W^-_μ` is the squared norm `‖W^+_μ‖²`, which is `((W^1_μ)² + (W^2_μ)²) / 2`. So a mass
term `m² W^+_μ W^{- μ}` gives each of `W^1_μ` and `W^2_μ` the mass term `m² / 2 * V_μ V^μ` of a
real vector field `V_μ` of mass `m`.

Lean labels the weak isospin bosons from `0`. The fields `W^1` and `W^2` are
`G.weakIsospinBoson 0` and `G.weakIsospinBoson 1`. The field `W^+` is `G.chargedWBoson`.

## ii. Key results

- `ElectroweakGaugeBosons.chargedWBoson` : the charged `W` boson `W^+_μ`.
- `ElectroweakGaugeBosons.norm_chargedWBoson_sq` : its squared norm is
  `((W^1_μ)² + (W^2_μ)²) / 2`.

## iii. Table of contents

- A. The charged W boson
- B. Its real and imaginary parts and its norm

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the fields `W^±_μ = (A^1_μ ∓ i A^2_μ) / √2`, with the weak isospin
  bosons written `A^a_μ`). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the fields `W^± = (W^1_μ ∓ i W^2_μ) / √2`),
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>. [ref: djouadi2008_anatomy]
* S. L. Glashow, Partial Symmetries of Weak Interactions, Nucl. Phys. 22 (1961), 579–588,
  Section 3, pp. 582–584 (the `SU(2) × U(1)` gauge bosons, including the charged intermediate
  vector bosons). <https://doi.org/10.1016/0029-5582(61)90469-2>. [ref: glashow_1961]
* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons. A scalar doublet gives the `W` and `Z` bosons their masses and
  leaves the photon massless. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* C. Quigg, Electroweak Symmetry Breaking in Historical Perspective, Section III.E (the massive
  charged `W` bosons, credited to Weinberg and Salam),
  <https://ar5iv.labs.arxiv.org/html/1503.01756#S3.SS5>. [ref: quigg_2015]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace ElectroweakGaugeBosons

/-!

## A. The charged W boson

-/

/-- The charged `W` boson of positive electric charge. It is the first weak isospin boson minus
  the imaginary unit times the second, divided by `√2`. Its complex conjugate is the charged `W`
  boson of negative electric charge. These are the charged bosons of the electroweak theory of
  Weinberg and Salam. -/
def chargedWBoson (G : ElectroweakGaugeBosons) : SpaceTime → Fin 1 ⊕ Fin 3 → ℂ := fun x μ =>
  (G.weakIsospinBoson 0 x μ - G.weakIsospinBoson 1 x μ * Complex.I) / (√2 : ℝ)

variable (G : ElectroweakGaugeBosons) (x : SpaceTime) (μ : Fin 1 ⊕ Fin 3)

/-- At each spacetime point and Lorentz index, the charged `W` boson is the complex combination
  of the first two weak isospin bosons, divided by `√2`. -/
lemma chargedWBoson_apply : G.chargedWBoson x μ =
    (G.weakIsospinBoson 0 x μ - G.weakIsospinBoson 1 x μ * Complex.I) / (√2 : ℝ) := rfl

/-!

## B. Its real and imaginary parts and its norm

-/

/-- The real part of the charged `W` boson is the first weak isospin boson divided by `√2`. -/
@[simp]
lemma chargedWBoson_re : (G.chargedWBoson x μ).re = G.weakIsospinBoson 0 x μ / √2 := by
  simp [chargedWBoson_apply]

/-- The imaginary part of the charged `W` boson is minus the second weak isospin boson divided
  by `√2`. -/
@[simp]
lemma chargedWBoson_im : (G.chargedWBoson x μ).im = -G.weakIsospinBoson 1 x μ / √2 := by
  simp [chargedWBoson_apply]

/-- The squared norm of the charged `W` boson is half the sum of the squares of the first two
  weak isospin bosons. -/
lemma norm_chargedWBoson_sq : ‖G.chargedWBoson x μ‖ ^ 2 =
    (G.weakIsospinBoson 0 x μ ^ 2 + G.weakIsospinBoson 1 x μ ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, chargedWBoson_re, chargedWBoson_im]
  ring_nf
  simp only [inv_pow, Real.sq_sqrt zero_le_two]
  ring

end ElectroweakGaugeBosons

end StandardModel
