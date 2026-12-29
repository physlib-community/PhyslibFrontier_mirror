/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Dispersion.Basic

/-!
# Bulk gap of the transverse-field Ising chain

## i. Overview

The gap is the minimum energy of one bulk quasiparticle. It is distinct from the
energy splitting between the lowest states in the two spin-parity sectors.

## ii. Key results

- `TransverseFieldIsingChain.gap_eq_mul_abs` evaluates the bottom of the band.

## iii. Table of contents

- A. The bulk quasiparticle gap

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  section 3.1.1, Eqs. (79)–(80) and the discussion of gap closure below Eq. (80),
  <https://arxiv.org/pdf/2009.09208#page=21>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

variable (C : TransverseFieldIsingChain)

/-! ## A. The bulk quasiparticle gap -/

/-- The lower edge of the continuous quasiparticle band. -/
def gap : ℝ := ⨅ k : ℝ, C.dispersion k

lemma gap_eq_dispersion_zero (hg : 0 ≤ C.fieldRatio) :
    C.gap = C.dispersion 0 :=
  le_antisymm (ciInf_le ⟨C.dispersion 0, by
    rintro _ ⟨k, rfl⟩; exact C.dispersion_zero_le hg k⟩ 0) (le_ciInf (C.dispersion_zero_le hg))

lemma gap_eq_mul_abs (hg : 0 ≤ C.fieldRatio) :
    C.gap = 2 * C.exchangeEnergy * |1 - C.fieldRatio| :=
  (C.gap_eq_dispersion_zero hg).trans C.dispersion_zero

/-- For nonnegative field ratio the bulk quasiparticle gap closes exactly when the
transverse-field energy equals the exchange energy. -/
lemma gap_eq_zero_iff (hg : 0 ≤ C.fieldRatio) :
    C.gap = 0 ↔ C.fieldRatio = 1 := by
  simp [C.gap_eq_mul_abs hg, C.exchangeEnergy_pos.ne', sub_eq_zero, @eq_comm ℝ 1 C.fieldRatio]

end Physlib.CondensedMatter.TransverseFieldIsingChain
