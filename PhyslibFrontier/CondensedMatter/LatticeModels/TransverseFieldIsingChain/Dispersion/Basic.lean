/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

/-!
# Quasiparticle dispersion of the transverse-field Ising chain

## i. Overview

We measure momentum in inverse lattice spacings.
We study the nonnegative energy branch of a momentum block using its normal and pairing
terms. Identifying these terms with the spin Hamiltonian is a separate step.

## ii. Key results

- `TransverseFieldIsingChain.dispersion_eq_mul_sqrt_sub` gives the cosine form of the band.
- `TransverseFieldIsingChain.dispersion_zero_le` places the band minimum at zero momentum
  for nonnegative field ratios.

## iii. Table of contents

- A. Quasiparticle dispersion

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eq. (54) for the coefficients at zero Fourier phase <https://arxiv.org/pdf/2009.09208#page=14>
  and Eq. (55) for the dispersion <https://arxiv.org/pdf/2009.09208#page=15>.
  We use the Ising case (κ = 1).
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real

variable (C : TransverseFieldIsingChain)

/-! ## A. Quasiparticle dispersion -/

/-- Single-quasiparticle energy at momentum `k`.
The transverse-field energy in units of the exchange energy is `C.fieldRatio`.
In units of twice the exchange energy, the normal coefficient is `C.fieldRatio - cos k`
and the pairing coefficient is `sin k`. -/
def dispersion (k : ℝ) : ℝ :=
  2 * C.exchangeEnergy * √((C.fieldRatio - cos k) ^ 2 + sin k ^ 2)

lemma dispersion_eq_mul_sqrt_sub (k : ℝ) :
    C.dispersion k = 2 * C.exchangeEnergy * √(1 + C.fieldRatio ^ 2 - 2 * C.fieldRatio * cos k) := by
  rw [dispersion,
    show (C.fieldRatio - cos k) ^ 2 + sin k ^ 2 =
      1 + C.fieldRatio ^ 2 - 2 * C.fieldRatio * cos k by
    nlinarith [sin_sq_add_cos_sq k]]

lemma continuous_dispersion : Continuous C.dispersion := by
  rw [funext C.dispersion_eq_mul_sqrt_sub]
  fun_prop

lemma dispersion_zero : C.dispersion 0 = 2 * C.exchangeEnergy * |1 - C.fieldRatio| := by
  simp [dispersion, sqrt_sq_eq_abs, abs_sub_comm C.fieldRatio]

/-- For nonnegative field ratio the band minimum occurs at zero momentum. -/
lemma dispersion_zero_le (hg : 0 ≤ C.fieldRatio) (k : ℝ) :
    C.dispersion 0 ≤ C.dispersion k := by
  rw [dispersion_eq_mul_sqrt_sub, dispersion_eq_mul_sqrt_sub, cos_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left
    (mul_le_of_le_one_right (mul_nonneg zero_le_two hg) (cos_le_one k)) _))
    (mul_nonneg zero_le_two C.exchangeEnergy_pos.le)

end Physlib.CondensedMatter.TransverseFieldIsingChain
