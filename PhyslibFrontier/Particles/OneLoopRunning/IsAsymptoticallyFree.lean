/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.OneLoopRunning.IsSolutionOn
/-!

# Asymptotic freedom at one loop

## i. Overview

A gauge coupling is asymptotically free when it becomes weak at high energies. Here this means
that the renormalisation group equation has a solution at every scale at and above the reference
scale `μ₀`, and that this solution tends to zero as the scale grows. Gross and Wilczek (1973) and,
independently, Politzer (1973) discovered the asymptotic freedom of the strong interaction.

At one loop this happens exactly when the one-loop coefficient `b₀` is positive. Then the beta
function `-b₀ g³ / (16π²)` is negative, and the coupling decreases as the scale grows. For
`b₀ = 0` the coupling stays at `g₀`. For `b₀ < 0` it grows, and it diverges at a finite scale
above `μ₀`.

The definition asks for a solution of the equation, not only for the limit of the formula
`runningCoupling`. Where `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` is negative that formula takes the value
zero in Lean, which has no physical meaning.

## ii. Key results

- `OneLoopRunning.IsAsymptoticallyFree` : a solution exists at and above the reference scale and
  tends to zero at high energies.
- `OneLoopRunning.isAsymptoticallyFree_iff` : this holds exactly when `b₀ > 0`.
- `OneLoopRunning.isAsymptoticallyFree_iff_betaFunction_neg` : this holds exactly when the beta
  function is negative at the reference coupling.

## iii. Table of contents

- A. Asymptotic freedom
- B. Asymptotic freedom and the sign of the one-loop coefficient

## iv. References

* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, abstract on p. 1343 (many non-Abelian gauge theories approach
  free-field theory at high energies, up to logarithmic corrections).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, abstract on p. 1346 (perturbation theory becomes arbitrarily good for
  Yang–Mills theories deep in the Euclidean region).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* Wikipedia contributors, Asymptotic freedom, section Discovery, which credits the discovery to
  Gross and Wilczek and, independently, to Politzer. It also lists earlier observations of the
  same effect by Vanyashin and Terent'ev, by Khriplovich and by 't Hooft.
  <https://en.wikipedia.org/wiki/Asymptotic_freedom#Discovery>.
  [ref: wikipedia_asymptotic_freedom]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 12.3 (the behaviour of a coupling at high energies for each sign of the beta function)
  and Section 16.7 (asymptotic freedom of quantum chromodynamics). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace OneLoopRunning

open Filter Set Topology

/-!

## A. Asymptotic freedom

-/

/-- The coupling is asymptotically free. The renormalisation group equation has a solution at every
  energy scale at and above the reference scale, and this solution tends to zero at high
  energies. -/
def IsAsymptoticallyFree (R : OneLoopRunning) : Prop :=
  ∃ g : ℝ → ℝ, R.IsSolutionOn g (Ici R.referenceScale) ∧ Tendsto g atTop (𝓝 0)

/-!

## B. Asymptotic freedom and the sign of the one-loop coefficient

-/

variable (R : OneLoopRunning)

/-- The coupling is asymptotically free exactly when the one-loop coefficient is positive. -/
lemma isAsymptoticallyFree_iff : R.IsAsymptoticallyFree ↔ 0 < R.oneLoopCoefficient := by
  refine ⟨fun ⟨g, h, ht⟩ => ?_, fun hb => ⟨R.runningCoupling, R.isSolutionOn_runningCoupling_Ici hb,
    R.tendsto_runningCoupling_atTop_zero hb⟩⟩
  by_contra hb
  exact h.not_tendsto_atTop_zero (not_lt.1 hb) (Ici_mem_atTop _) ht

/-- The coupling is asymptotically free exactly when the beta function is negative at the
  reference coupling. -/
lemma isAsymptoticallyFree_iff_betaFunction_neg :
    R.IsAsymptoticallyFree ↔ R.betaFunction R.referenceCoupling < 0 := by
  rw [isAsymptoticallyFree_iff, R.betaFunction_neg_iff R.referenceCoupling_pos]

end OneLoopRunning
