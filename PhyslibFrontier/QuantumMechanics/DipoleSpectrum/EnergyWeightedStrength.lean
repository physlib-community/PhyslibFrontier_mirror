/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.DipoleSpectrum.Basic
/-!

# The energy weighted strength of a dipole spectrum

## i. Overview

Bethe's self-energy of a bound electron grows logarithmically with the photon energy cutoff. The
coefficient of this logarithm is the sum of the squared momentum matrix elements `|⟨m|p|n⟩|²`,
each weighted by its excitation energy `E_m - E_n`. Here `p` is the momentum operator, `n` is the
bound state and `m` runs over the intermediate states. This sum is the energy weighted strength
of the dipole spectrum. A sum rule fixes its value through the double commutator of the
momentum operator with the Hamiltonian.

## ii. Key results

- `DipoleSpectrum.energyWeightedStrength` : the sum `Σ (E_m - E_n) |⟨m|p|n⟩|²`.

## iii. Table of contents

- A. The energy weighted strength

## iv. References

* Wikipedia, Sum rule in quantum mechanics, section "Derivation of sum rules", the case `k = 1`,
  applied to the components of the momentum operator,
  <https://en.wikipedia.org/wiki/Sum_rule_in_quantum_mechanics>.
  [ref: wikipedia_sum_rule_quantum_mechanics]
* H. A. Bethe, The Electromagnetic Shift of Energy Levels, Phys. Rev. 72 (1947), 339–341, the
  whole paper, the original nonrelativistic calculation,
  <https://doi.org/10.1103/PhysRev.72.339>. [ref: bethe_1947]

-/

@[expose] public section

namespace QuantumMechanics
namespace DipoleSpectrum
open MeasureTheory

variable (S : DipoleSpectrum)

/-!
## A. The energy weighted strength
-/

/-- The energy weighted strength `Σ (E_m - E_n) |⟨m|p|n⟩|²` of the dipole spectrum, fixed by a
sum rule. Here `p` is the momentum operator, `n` is the bound state with energy `E_n`
and the sum runs over the intermediate states `m` with energies `E_m`. -/
noncomputable def energyWeightedStrength : ℝ := ∫ ω, ω ∂S.strength

lemma energyWeightedStrength_eq : S.energyWeightedStrength = ∫ ω, ω ∂S.strength := rfl

end DipoleSpectrum
end QuantumMechanics
