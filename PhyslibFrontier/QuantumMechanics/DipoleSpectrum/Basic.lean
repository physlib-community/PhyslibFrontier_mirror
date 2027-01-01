/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!

# The dipole spectrum of a bound state

## i. Overview

A bound electron in the state `n` can make virtual transitions to intermediate states `m`.
Its coupling to light in the dipole approximation is set by the squared momentum matrix elements
`|⟨m|p|n⟩|²`. The dipole spectrum records how they are distributed over the excitation energies
`ω = E_m - E_n`. It is a measure, so that it covers both discrete and continuum intermediate
states.

The total strength is the expectation value of the squared momentum, so it is finite. The
excitation energies are bounded below, because the Hamiltonian is. An excited state has downward
transitions, with negative `ω`. We assume that the first moment and its logarithmic moment
converge absolutely.

## ii. Key results

- `DipoleSpectrum` : the momentum transition strength of a bound state.

## iii. Table of contents

- A. The spectrum
- B. The logarithmic moment in units of a reference energy

## iv. References

* H. A. Bethe, The Electromagnetic Shift of Energy Levels, Phys. Rev. 72 (1947), 339–341, the
  whole paper, the original nonrelativistic calculation,
  <https://doi.org/10.1103/PhysRev.72.339>. [ref: bethe_1947]
* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section VIII A 1,
  the treatment of soft photons with intermediate states in the dipole approximation,
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S8.E40>. [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
open MeasureTheory Real

/-!
## A. The spectrum
-/

/-- The dipole spectrum of a bound state, which is the distribution of its squared momentum
transition matrix elements over the excitation energies of the intermediate states. -/
structure DipoleSpectrum where
  /-- The squared matrix elements `|⟨m|p|n⟩|²` of the momentum operator `p` between the bound
  state `n` and the intermediate states `m`, distributed over the excitation energies
  `ω = E_m - E_n`, where `E_m` and `E_n` are the energies of these states. -/
  strength : Measure ℝ
  /-- The expectation value of the squared momentum is finite. -/
  isFiniteMeasure_strength : IsFiniteMeasure strength
  /-- The excitation energies are bounded below. -/
  exists_ae_neg_le : ∃ B : ℝ, ∀ᵐ ω ∂strength, -B ≤ ω
  /-- The energy weighted strength converges. -/
  integrable_id : Integrable (fun ω : ℝ => ω) strength
  /-- The logarithmic energy weighted strength converges. -/
  integrable_mul_log : Integrable (fun ω : ℝ => ω * log ω) strength

namespace DipoleSpectrum

instance (S : DipoleSpectrum) : IsFiniteMeasure S.strength := S.isFiniteMeasure_strength

/-!
## B. The logarithmic moment in units of a reference energy
-/

lemma integrable_mul_log_div (S : DipoleSpectrum) {E₀ : ℝ} (hE : E₀ ≠ 0) :
    Integrable (fun ω : ℝ => ω * log (ω / E₀)) S.strength := by
  have h : (fun ω : ℝ => ω * log (ω / E₀)) = fun ω => ω * log ω - ω * log E₀ := by
    funext ω
    by_cases hω : ω = 0
    · simp [hω]
    rw [log_div hω hE]
    ring
  rw [h]
  exact S.integrable_mul_log.sub (S.integrable_id.mul_const _)

end DipoleSpectrum
end QuantumMechanics
