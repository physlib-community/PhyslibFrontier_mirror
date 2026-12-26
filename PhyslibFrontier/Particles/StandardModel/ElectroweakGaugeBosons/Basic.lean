/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
/-!

# The electroweak gauge bosons

## i. Overview

The electroweak theory has four gauge bosons before symmetry breaking. The three bosons
`W^1_μ, W^2_μ, W^3_μ` belong to the weak isospin group `SU(2)`. The boson `B_μ` belongs to the
hypercharge group `U(1)`. Each is a real vector field on spacetime. It gives a real number for
each spacetime point `x` and Lorentz index `μ`.

The fields are in their usual normalization. The gauge couplings are not absorbed into them. In
Lean the weak isospin bosons are the field `weakIsospinBoson`, labelled from `0`. The fields
`W^1, W^2, W^3` are `weakIsospinBoson 0, weakIsospinBoson 1, weakIsospinBoson 2`. The field `B`
is `hyperchargeBoson`. No smoothness is assumed.

The Higgs vacuum mixes these fields. The fields `W^1` and `W^2` combine into the charged `W`
bosons. The fields `W^3` and `B` combine into the `Z` boson and the photon.

## ii. Key results

- `StandardModel.ElectroweakGaugeBosons` : the gauge bosons `W^1_μ, W^2_μ, W^3_μ` and `B_μ` of
  the electroweak theory.

## iii. Table of contents

- A. The gauge bosons

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the gauge bosons `A^a_μ` and `B_μ` of the Glashow-Weinberg-Salam
  theory). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.1 (the gauge fields `W^a_μ` and `B_μ` of the Standard Model),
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

## A. The gauge bosons

-/

/-- The gauge bosons of the electroweak theory before symmetry breaking, in their usual
  normalization. They are the three weak isospin bosons and the hypercharge boson. The theory is
  that of Glashow, Weinberg and Salam. -/
@[ext]
structure ElectroweakGaugeBosons where
  /-- The weak isospin gauge bosons `W^1_μ, W^2_μ, W^3_μ`, labelled `0, 1, 2`. Each gives a real
    number for each spacetime point and Lorentz index. -/
  weakIsospinBoson : Fin 3 → SpaceTime → Fin 1 ⊕ Fin 3 → ℝ
  /-- The hypercharge gauge boson `B_μ`. It gives a real number for each spacetime point and
    Lorentz index. -/
  hyperchargeBoson : SpaceTime → Fin 1 ⊕ Fin 3 → ℝ

end StandardModel
