/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.SchrodingerRepresentation
public import PhyslibFrontier.QuantumMechanics.Operators.StateObservables.Variance
/-!

# The uncertainty relation of position and momentum

## i. Overview

A particle in `n` dimensions has the Hilbert space `L²(ℝⁿ)`. Its position operator along the `j`-th
axis is `𝓧 volume j`, multiplication by the `j`-th coordinate. Its momentum operator along the same
axis is `𝓟 j`, which acts as `-iℏ∂_j` on the Schwartz functions.

Position and momentum along the same axis cannot both be sharp in one state. Their standard
deviations satisfy Heisenberg's uncertainty relation `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`.

The relation follows from the canonical commutation relations. The momentum operator, and the
position operator on the Schwartz functions, are field operators of the Schrödinger representation
`CCRRepresentation.schrodingerRepresentation`. The uncertainty relation of field operators is
`CCRRepresentation.heisenberg_uncertainty`.

## ii. Key results

- `heisenberg_uncertainty_position_momentum` : Heisenberg's uncertainty relation
  `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`.

## iii. Table of contents

- A. Heisenberg's uncertainty relation

## iv. References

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
* J. Hilgevoord and J. Uffink, The Uncertainty Principle, Stanford Encyclopedia of Philosophy,
  Section 2.5, equation (9) (Kennard's relation for position and momentum) and equation (12)
  (Robertson's relation for any two observables).
  <https://plato.stanford.edu/entries/qt-uncertainty/#MathElab>.
  [ref: hilgevoord_uffink_uncertainty_principle]
* Wikipedia contributors, Uncertainty principle, section Examples (the relation
  `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`, obtained from the commutator of position and momentum).
  <https://en.wikipedia.org/wiki/Uncertainty_principle#Examples>.
  [ref: wikipedia_uncertainty_principle]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 12 (the uncertainty principle).
  [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

open Constants LinearPMap MeasureTheory SpaceDHilbertSpace

/-!

## A. Heisenberg's uncertainty relation

-/

/-- In every normalised state `ψ` given by a Schwartz function, the standard deviations of the
position `𝓧 volume j` and the momentum `𝓟 j` along the `j`-th axis satisfy Heisenberg's uncertainty
relation `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`. Kennard (1927) was the first to prove it. -/
lemma heisenberg_uncertainty_position_momentum {n : ℕ} (j : Fin n) (ψ : SchwartzSubmodule n)
    (hψ : ‖(ψ : SpaceDHilbertSpace n)‖ = 1) :
    ℏ / 2 ≤ standardDeviation (𝓧 volume j)
        ⟨ψ, mulOperator_domain_ge_of_hasTemperateGrowth (by fun_prop) volume ψ.2⟩ *
      standardDeviation (𝓟 j) ψ := by
  have h := (CCRRepresentation.schrodingerRepresentation n).heisenberg_uncertainty
    (Space.basis j, 0) (0, (ℏ : ℝ) • Space.basis j) ψ hψ
  have hQ := CCRRepresentation.polynomialOperator_schrodingerRepresentation_position_le j
  have hP := schrodingerRepresentationFieldOperator_zero_hbar_basis j
  rw [CCRSystem.position_eq, CCRRepresentation.polynomialOperator_ccrSystem] at hQ
  refine le_trans ?_ (h.trans_eq (congrArg₂ (· * ·)
    (standardDeviation_eq_of_le hQ ψ) (standardDeviation_eq_of_le hP.le ψ)))
  simp [abs_of_pos ℏ_pos]

end QuantumMechanics
