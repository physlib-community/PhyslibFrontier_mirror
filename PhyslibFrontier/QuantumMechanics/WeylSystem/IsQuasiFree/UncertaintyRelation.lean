/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Generator
/-!

# The uncertainty relation in a quasi-free state

## i. Overview

Let `Ψ` be a quasi-free state with covariance `η` of a Weyl system, for an antisymmetric symplectic
form `ω` on phase space. The field operators `Φ(x)` and `Φ(y)` of two phase-space vectors `x` and
`y` have the variances `η(x, x)/2` and `η(y, y)/2`, and the commutator `[Φ(x), Φ(y)] = iω(x, y)`. In
this module we show that the fluctuations of two fields that do not commute cannot both be small.

The Robertson–Schrödinger relation bounds the product of the variances from below by the commutator
and the symmetrised covariance `(η(x, y) + η(y, x))/4` of the two fields. It is the Cauchy–Schwarz
inequality for the states `Φ(x) Ψ` and `Φ(y) Ψ`. Heisenberg's relation is the weaker bound without
the covariance.

## ii. Key results

- `WeylSystem.IsQuasiFree.robertson_schrodinger_uncertainty` : the Robertson–Schrödinger
  uncertainty relation.
- `WeylSystem.IsQuasiFree.heisenberg_uncertainty` : Heisenberg's uncertainty relation.

## iii. Table of contents

- A. The Robertson–Schrödinger uncertainty relation
- B. Heisenberg's uncertainty relation

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1, Theorem 9.3, part (2) (Heisenberg's relation with an extra factor `2` on
  the right), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem3.
  [ref: derezinski2006]
* W. Heisenberg, Über den anschaulichen Inhalt der quantentheoretischen Kinematik und Mechanik,
  Z. Phys. 43 (1927), 172–198, Section 1, equation (1), p. 175 (the uncertainty relation for
  position and momentum). English translation, The Actual Content of Quantum Theoretical
  Kinematics and Mechanics, NASA TM-77379 (1983), equation (1) on its page 5,
  https://ntrs.nasa.gov/api/citations/19840008978/downloads/19840008978.pdf#page=7.
  [ref: heisenberg_1927]
* E. H. Kennard, Zur Quantenmechanik einfacher Bewegungstypen, Z. Phys. 44 (1927), 326–352,
  Section 2, subsection Das Unbestimmtheitsgesetz, equation (27), p. 339 (the first proof of the
  relation between the standard deviations of position and momentum).
  <https://archive.org/details/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_44/page/339>.
  [ref: kennard_1927]
* B.-G. Englert, Uncertainty relations revisited, Section 4, equation (22) (the relation of
  Kennard's equation (27) in modern notation). <https://arxiv.org/html/2310.05039v3#S4.E22>.
  [ref: englert_uncertainty_2023]
* H. P. Robertson, The Uncertainty Principle, Phys. Rev. 34 (1929), 163–164, p. 163, fourth
  displayed equation, which is unnumbered (the uncertainty relation for any two observables, with
  their commutator on the right). The proof is on p. 164.
  <https://archive.org/details/sim_physical-review_1929-07-01_34_1/page/163>.
  [ref: robertson1929uncertainty]
* E. Schrödinger, Zum Heisenbergschen Unschärfeprinzip, Sitzungsberichte der Preussischen Akademie
  der Wissenschaften, Physikalisch-mathematische Klasse (1930), 296–303 (the stronger relation
  with the covariance of the two observables). English translation by A. Angelow and
  M.-C. Batoni, About Heisenberg Uncertainty Relation, Section 1, equation (9),
  https://arxiv.org/pdf/quant-ph/9903100v3#page=4. [ref: schrodinger1930heisenberg]
* J. Hilgevoord and J. Uffink, The Uncertainty Principle, Stanford Encyclopedia of Philosophy,
  Section 2.5, equation (9) (Kennard's relation for position and momentum) and equation (12)
  (Robertson's relation for any two observables).
  <https://plato.stanford.edu/entries/qt-uncertainty/#MathElab>.
  [ref: hilgevoord_uffink_uncertainty_principle]
* Wikipedia contributors, Uncertainty principle, section Mathematical formalism (the Robertson
  and the Robertson–Schrödinger uncertainty relations).
  <https://en.wikipedia.org/wiki/Uncertainty_principle#Mathematical_formalism>.
  [ref: wikipedia_uncertainty_principle]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem ω (H →L[ℂ] H)} {η : LinearMap.BilinForm ℝ V} {Ψ : H}

/-!

## A. The Robertson–Schrödinger uncertainty relation

-/

/-- The **Robertson–Schrödinger uncertainty relation** for an antisymmetric symplectic form `ω`. In
a quasi-free state with covariance `η`, the product of the variances `η(x, x)/2` and `η(y, y)/2` of
the fields of two phase-space vectors `x` and `y` is at least
`((η(x, y) + η(y, x))/4)² + ω(x, y)²/4`. The inequality below is this bound multiplied by four.
The relation for any two observables is due to Schrödinger (1930), who strengthened the relation of
Robertson (1929). -/
lemma IsQuasiFree.robertson_schrodinger_uncertainty (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt)
    (x y : V) :
    ((η x y + η y x) / 2) ^ 2 + ω x y ^ 2 ≤ η x x * η y y := by
  have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (W.generator x ⟨Ψ, h.mem_domain_generator x⟩) (W.generator y ⟨Ψ, h.mem_domain_generator y⟩)) 2
  have hre : ((η x y + η y x : ℂ) / 4 + I * ω x y / 2).re = (η x y + η y x) / 4 := by simp
  have him : ((η x y + η y x : ℂ) / 4 + I * ω x y / 2).im = ω x y / 2 := by simp
  rw [mul_pow, h.norm_generator_sq hω, h.norm_generator_sq hω, h.inner_generator_generator,
    Complex.sq_norm, normSq_apply, hre, him] at hle
  linarith

/-!

## B. Heisenberg's uncertainty relation

-/

/-- **Heisenberg's uncertainty relation** for an antisymmetric symplectic form `ω`. In a quasi-free
state with covariance `η`, the product of the standard deviations `√(η(x, x)/2)` and `√(η(y, y)/2)`
of the fields of two phase-space vectors `x` and `y` is at least `|ω(x, y)|/2`. The inequality below
is this bound multiplied by two. Kennard (1927) proved the relation for position and momentum, and
Robertson (1929) for any two observables. -/
lemma IsQuasiFree.heisenberg_uncertainty (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    |ω x y| ≤ √(η x x) * √(η y y) := by
  rw [← Real.sqrt_mul (h.apply_self_nonneg hω x)]
  exact Real.abs_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (h.robertson_schrodinger_uncertainty hω x y))

end WeylSystem

end QuantumMechanics
