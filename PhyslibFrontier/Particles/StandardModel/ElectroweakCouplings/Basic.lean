/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# The electroweak gauge couplings

## i. Overview

The electroweak theory has two gauge couplings. The coupling `g` belongs to the weak isospin
group `SU(2)`. The coupling `g'` belongs to the hypercharge group `U(1)`. They set how strongly
the gauge bosons `W^1_μ, W^2_μ, W^3_μ` and `B_μ` couple to the other fields.

Take a field with weak isospin generators `T_1, T_2, T_3` and hypercharge `Y`. Its covariant
derivative is `D_μ = ∂_μ - i g (W^1_μ T_1 + W^2_μ T_2 + W^3_μ T_3) - i g' Y B_μ`. The hypercharge
is normalized as in `StandardModel.hypercharge`. The electric charge is then `Q = T_3 + Y`.

The couplings are real numbers. No sign is assumed for them. With `g' = 0` the hypercharge boson
`B_μ` decouples. Only the weak isospin bosons are then left.

In Lean the coupling `g` is the field `weakIsospinCoupling` and the coupling `g'` is the field
`hyperchargeCoupling`.

## ii. Key results

- `StandardModel.ElectroweakCouplings` : the gauge couplings of the electroweak theory, the
  weak isospin coupling `g` and the hypercharge coupling `g'`.

## iii. Table of contents

- A. The couplings

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the couplings `g` and `g'` in the covariant derivative of the
  Glashow-Weinberg-Salam theory). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.1 (the couplings, written there as `g_2` and `g_1`, with hypercharge
  normalized as `Q = T_3 + Y / 2`),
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

namespace StandardModel

/-!

## A. The couplings

-/

/-- The gauge couplings of the electroweak theory of Glashow, Weinberg and Salam. -/
@[ext]
structure ElectroweakCouplings where
  /-- The gauge coupling of the weak isospin group `SU(2)`, written `g` in the literature. -/
  weakIsospinCoupling : ℝ
  /-- The gauge coupling of the hypercharge group `U(1)`, written `g'` in the literature. -/
  hyperchargeCoupling : ℝ

end StandardModel
