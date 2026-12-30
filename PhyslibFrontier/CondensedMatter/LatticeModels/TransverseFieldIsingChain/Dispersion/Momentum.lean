/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Dispersion.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.OppositeMode

/-!
# Dispersion on the Ising momentum grid

## i. Overview

The one-site translation phase determines the quasiparticle energy on either
fermion momentum grid.

## ii. Key results

- `dispersion_momentum_eq` relates the dispersion to the bond coefficient.
- `dispersion_momentum_oppositeMode` gives the symmetry under momentum reversal.

## iii. Table of contents

- A. Magnitude of the bond coefficient

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (54) and (55), <https://arxiv.org/pdf/2009.09208#page=14> and
  <https://arxiv.org/pdf/2009.09208#page=15>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) {n : ℕ}

/-! ## A. Magnitude of the bond coefficient -/

/-- The quasiparticle energy is twice the exchange energy times the modulus of the
momentum bond coefficient. -/
lemma dispersion_momentum_eq (k : Fin (n + 1)) :
    C.dispersion (b.momentum n k) =
      2 * C.exchangeEnergy * ‖(C.fieldRatio : ℂ) - b.translationPhase k‖ := by
  simp [dispersion, Complex.norm_def, Complex.normSq_apply, b.translationPhase_re,
    b.translationPhase_im, sq]

/-- Opposite modes have equal quasiparticle energies. -/
lemma dispersion_momentum_oppositeMode (k : Fin (n + 1)) :
    C.dispersion (b.momentum n (b.oppositeMode k)) = C.dispersion (b.momentum n k) := by
  rw [C.dispersion_momentum_eq, C.dispersion_momentum_eq, b.translationPhase_oppositeMode,
    Complex.star_def, ← Complex.conj_ofReal C.fieldRatio, ← map_sub,
    Complex.norm_conj, Complex.conj_ofReal]

end Physlib.CondensedMatter.TransverseFieldIsingChain
