/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.HarmonicChain.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# Dispersion relation of the monatomic harmonic chain

## i. Overview

The acoustic branch gives a nonnegative angular frequency for each wavenumber.
The plane-wave calculation in `PlaneWave.lean` derives this relation from the spring forces.

## ii. Key results

- `HarmonicChain.dispersion` : the angular frequency on the acoustic branch.
- `HarmonicChain.dispersion_eq` : the explicit dispersion relation.
- `HarmonicChain.dispersion_nonneg` : the frequency is nonnegative.
- `HarmonicChain.dispersion_sq` : the square of the frequency.

## iii. Table of contents

- A. Dispersion relation

## iv. References

* David Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public noncomputable section

open Real

namespace Physlib.CondensedMatter.HarmonicChain

variable (C : HarmonicChain)

/-!

## A. Dispersion relation

-/

/-- Angular frequency on the acoustic branch at wavenumber `k`. -/
def dispersion (k : ℝ) : ℝ :=
  2 * √(C.springConstant / C.mass) * |sin (k * C.spacing / 2)|

/-- The normal-mode frequency at wavenumber `k` equals `2 √(K / m) |sin(k a / 2)|`, where `K` is
the spring constant, `m` is the mass of each atom, and `a` is the lattice spacing. -/
lemma dispersion_eq (k : ℝ) :
    C.dispersion k = 2 * √(C.springConstant / C.mass) * |sin (k * C.spacing / 2)| :=
  rfl

/-- The normal-mode frequency is nonnegative at every wavenumber. -/
lemma dispersion_nonneg (k : ℝ) : 0 ≤ C.dispersion k := by
  rw [dispersion_eq]
  positivity

/-- The square of the normal-mode frequency at wavenumber `k` is `4 (K / m) sin²(k a / 2)`,
where `K`, `m` and `a` are the spring constant, mass and lattice spacing of the chain. -/
lemma dispersion_sq (k : ℝ) :
    C.dispersion k ^ 2 =
      4 * (C.springConstant / C.mass) * sin (k * C.spacing / 2) ^ 2 := by
  rw [dispersion_eq, mul_pow, mul_pow, sq_abs,
    Real.sq_sqrt (div_pos C.springConstant_pos C.mass_pos).le]
  ring

end Physlib.CondensedMatter.HarmonicChain
