/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# The transverse-field Ising chain

## i. Overview

The exchange interaction favors alignment along the z axis while the transverse field
favors polarization along the x axis. The same couplings describe every chain length.

## ii. Key results

- `TransverseFieldIsingChain` specifies the two uniform couplings.

## iii. Table of contents

- A. Chain parameters

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  sections 3 and 3.1.1 (with the x and z axes interchanged),
  <https://arxiv.org/pdf/2009.09208#page=11> and <https://arxiv.org/pdf/2009.09208#page=21>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter

/-! ## A. Chain parameters -/

/-- Uniform ferromagnetic Ising chain in a transverse field. -/
structure TransverseFieldIsingChain where
  /-- Exchange energy. -/
  exchangeEnergy : ℝ
  /-- Signed transverse-field energy in units of the exchange energy. -/
  fieldRatio : ℝ
  /-- The exchange favors parallel spins. -/
  exchangeEnergy_pos : 0 < exchangeEnergy

end Physlib.CondensedMatter
