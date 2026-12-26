/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.OneLoopRunning.IsAsymptoticallyFree
public import PhyslibFrontier.Particles.QuantumChromodynamics.Basic
/-!

# The one-loop running of the strong coupling

## i. Overview

The strong coupling `g` of quantum chromodynamics runs with the energy scale `μ` by the one-loop
renormalisation group equation `μ dg/dμ = -b₀ g³ / (16π²)`, with `b₀ = 11N/3 - 2n_f/3`. A
measurement of the coupling `g₀` at a reference scale `μ₀` fixes the running.

The strong coupling is asymptotically free exactly when `b₀ > 0`, that is when there are fewer
than `11N/2` quark flavors. With three colors this means at most sixteen flavors. The asymptotic
freedom of the strong interaction was discovered by Gross and Wilczek (1973) and, independently,
by Politzer (1973).

## ii. Key results

- `QuantumChromodynamics.oneLoopRunning` : the one-loop running of the strong coupling from a
  reference scale and a reference coupling.
- `QuantumChromodynamics.isAsymptoticallyFree_oneLoopRunning_iff` : the strong coupling is
  asymptotically free exactly when `n_f < 11N/2`.
- `QuantumChromodynamics.isAsymptoticallyFree_oneLoopRunning_iff_of_numberOfColors_eq_three` :
  with three colors it is asymptotically free exactly when `n_f ≤ 16`.

## iii. Table of contents

- A. The one-loop running of the strong coupling
- B. Asymptotic freedom of the strong coupling

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 16.7 (asymptotic freedom of quantum chromodynamics) and Section 17.2 (the one-loop
  running of the strong coupling). [ref: peskin_schroeder_qft]
* D. J. Gross, Twenty Five Years of Asymptotic Freedom, Section 3.4, equation (3) and the text
  around it (the one-loop coefficient with quarks, and asymptotic freedom of `SU(3)` with at most
  sixteen quark flavors).
  <https://ar5iv.labs.arxiv.org/html/hep-th/9809060#S3.E3>.
  [ref: gross_asymptotic_freedom_1999]
* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, abstract on p. 1343 (many non-Abelian gauge theories approach
  free-field theory at high energies, proposed there for the strong interactions).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, abstract on p. 1346 (perturbation theory becomes arbitrarily good for
  Yang–Mills theories deep in the Euclidean region).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equation (3.13) and the text after equation (3.7) (the one-loop running for three colors, with
  a positive coefficient for `n_f ≤ 16`). <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>.
  [ref: deur_brodsky_deteramond_2016]
* Wikipedia contributors, Asymptotic freedom, section Calculating asymptotic freedom (asymptotic
  freedom with sixteen or fewer quark flavors).
  <https://en.wikipedia.org/wiki/Asymptotic_freedom#Calculating_asymptotic_freedom>.
  [ref: wikipedia_asymptotic_freedom]

-/

@[expose] public section

noncomputable section

namespace QuantumChromodynamics

variable (Q : QuantumChromodynamics) (μ₀ g₀ : ℝ) (hμ₀ : 0 < μ₀) (hg₀ : 0 < g₀)

/-!

## A. The one-loop running of the strong coupling

-/

/-- The one-loop running of the strong coupling, with the one-loop coefficient
  `b₀ = 11N/3 - 2n_f/3` and the coupling `g₀` measured at the reference scale `μ₀`. -/
def oneLoopRunning : OneLoopRunning where
  oneLoopCoefficient := Q.oneLoopCoefficient
  referenceScale := μ₀
  referenceCoupling := g₀
  referenceScale_pos := hμ₀
  referenceCoupling_pos := hg₀

/-- The one-loop coefficient of the running of the strong coupling is `11N/3 - 2n_f/3`. -/
@[simp]
lemma oneLoopRunning_oneLoopCoefficient :
    (Q.oneLoopRunning μ₀ g₀ hμ₀ hg₀).oneLoopCoefficient = Q.oneLoopCoefficient := rfl

/-- The reference scale of the running of the strong coupling is `μ₀`. -/
@[simp]
lemma oneLoopRunning_referenceScale : (Q.oneLoopRunning μ₀ g₀ hμ₀ hg₀).referenceScale = μ₀ := rfl

/-- The reference coupling of the running of the strong coupling is `g₀`. -/
@[simp]
lemma oneLoopRunning_referenceCoupling :
    (Q.oneLoopRunning μ₀ g₀ hμ₀ hg₀).referenceCoupling = g₀ := rfl

/-!

## B. Asymptotic freedom of the strong coupling

-/

/-- The strong coupling is asymptotically free exactly when there are fewer than `11N/2` quark
  flavors. -/
lemma isAsymptoticallyFree_oneLoopRunning_iff :
    (Q.oneLoopRunning μ₀ g₀ hμ₀ hg₀).IsAsymptoticallyFree ↔
      (Q.numberOfFlavors : ℝ) < 11 * Q.numberOfColors / 2 := by
  rw [OneLoopRunning.isAsymptoticallyFree_iff, oneLoopRunning_oneLoopCoefficient,
    oneLoopCoefficient_pos_iff]

/-- With three colors the strong coupling is asymptotically free exactly when there are at most
  sixteen quark flavors. -/
lemma isAsymptoticallyFree_oneLoopRunning_iff_of_numberOfColors_eq_three
    (hN : Q.numberOfColors = 3) :
    (Q.oneLoopRunning μ₀ g₀ hμ₀ hg₀).IsAsymptoticallyFree ↔ Q.numberOfFlavors ≤ 16 := by
  rw [OneLoopRunning.isAsymptoticallyFree_iff, oneLoopRunning_oneLoopCoefficient,
    oneLoopCoefficient_pos_iff_of_numberOfColors_eq_three Q hN]

end QuantumChromodynamics
