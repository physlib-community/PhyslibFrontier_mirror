/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
/-!

# Quantum chromodynamics with `N` colors and `n_f` quark flavors

## i. Overview

Quantum chromodynamics is the gauge theory of the strong interaction. Its gauge group is `SU(N)`,
with `N = 3` colors in nature. The quarks are Dirac fermions in the fundamental representation.
There are `n_f` flavors of them.

At one loop the beta function of the gauge coupling is `-b₀ g³ / (16π²)`. The gluons contribute
`11N/3` to the one-loop coefficient `b₀`, and each quark flavor contributes `-2/3`. So
`b₀ = 11N/3 - 2n_f/3`. It is positive exactly when `n_f < 11N/2`. For `N = 3` this means
`n_f ≤ 16`. A positive `b₀` makes the strong interaction asymptotically free, a property
discovered by Gross and Wilczek (1973) and, independently, by Politzer (1973).

## ii. Key results

- `QuantumChromodynamics` : the numbers of colors and of quark flavors.
- `QuantumChromodynamics.oneLoopCoefficient` : the one-loop coefficient `11N/3 - 2n_f/3`.
- `QuantumChromodynamics.oneLoopCoefficient_pos_iff` : it is positive exactly when
  `n_f < 11N/2`.
- `QuantumChromodynamics.oneLoopCoefficient_pos_iff_of_numberOfColors_eq_three` : for three
  colors it is positive exactly when `n_f ≤ 16`.

## iii. Table of contents

- A. The numbers of colors and flavors
- B. The one-loop coefficient

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 16.5 (the one-loop beta function of a non-Abelian gauge theory with fermions) and
  Section 16.7 (the one-loop coefficient of quantum chromodynamics). [ref: peskin_schroeder_qft]
* D. J. Gross, Twenty Five Years of Asymptotic Freedom, Section 3.4, equation (3) and the text
  around it (the one-loop coefficient with quarks, and the bound of sixteen quark flavors for
  `SU(3)`). The coefficient `b₁` there is `-b₀ / 2`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9809060#S3.E3>.
  [ref: gross_asymptotic_freedom_1999]
* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, abstract on p. 1343 (the discovery of asymptotic freedom:
  many non-Abelian gauge theories approach free-field theory at high energies).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, abstract on p. 1346 (the independent discovery of asymptotic freedom:
  perturbation theory becomes arbitrarily good for Yang–Mills theories deep in the Euclidean
  region).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equation (3.7) and the text after it (the coefficient `11 - 2n_f/3` for three colors, positive
  for `n_f ≤ 16`). <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>.
  [ref: deur_brodsky_deteramond_2016]
* Wikipedia contributors, Asymptotic freedom, section Calculating asymptotic freedom (the one-loop
  beta function for `SU(N)` with `n_f` quark flavors, in terms of `α = g² / (4π)`).
  <https://en.wikipedia.org/wiki/Asymptotic_freedom#Calculating_asymptotic_freedom>.
  [ref: wikipedia_asymptotic_freedom]

-/

@[expose] public section

noncomputable section

/-!

## A. The numbers of colors and flavors

-/

/-- Quantum chromodynamics with gauge group `SU(N)` and `n_f` flavors of quarks in the
  fundamental representation. -/
structure QuantumChromodynamics where
  /-- The number of colors, written `N` in the literature. -/
  numberOfColors : ℕ
  /-- The number of quark flavors, written `n_f` in the literature. -/
  numberOfFlavors : ℕ
  /-- The gauge group `SU(N)` is non-Abelian, so there are at least two colors. -/
  two_le_numberOfColors : 2 ≤ numberOfColors

namespace QuantumChromodynamics

variable (Q : QuantumChromodynamics)

/-!

## B. The one-loop coefficient

-/

/-- The coefficient `b₀ = 11N/3 - 2n_f/3` of the one-loop beta function of the strong coupling. -/
def oneLoopCoefficient : ℝ := 11 * Q.numberOfColors / 3 - 2 * Q.numberOfFlavors / 3

/-- The one-loop coefficient is `11N/3 - 2n_f/3`. -/
lemma oneLoopCoefficient_eq :
    Q.oneLoopCoefficient = 11 * Q.numberOfColors / 3 - 2 * Q.numberOfFlavors / 3 := rfl

/-- The one-loop coefficient is positive exactly when there are fewer than `11N/2` quark
  flavors. -/
lemma oneLoopCoefficient_pos_iff :
    0 < Q.oneLoopCoefficient ↔ (Q.numberOfFlavors : ℝ) < 11 * Q.numberOfColors / 2 := by
  rw [oneLoopCoefficient_eq]
  constructor <;> intro h <;> linarith

/-- With three colors the one-loop coefficient is positive exactly when there are at most sixteen
  quark flavors. -/
lemma oneLoopCoefficient_pos_iff_of_numberOfColors_eq_three (hN : Q.numberOfColors = 3) :
    0 < Q.oneLoopCoefficient ↔ Q.numberOfFlavors ≤ 16 := by
  rw [oneLoopCoefficient_pos_iff, hN]
  constructor
  · intro h
    have h' : (Q.numberOfFlavors : ℝ) < 17 := by push_cast at h; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h')
  · intro h
    have h' : (Q.numberOfFlavors : ℝ) ≤ 16 := by exact_mod_cast h
    push_cast
    linarith

end QuantumChromodynamics
