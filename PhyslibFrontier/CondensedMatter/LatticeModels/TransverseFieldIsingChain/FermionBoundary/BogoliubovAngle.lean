/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.Dispersion.Momentum

/-!
# Bogoliubov angle for the Ising ring

## i. Overview

The complex coefficient of a momentum bond contains both the normal and pairing
energies. Its modulus fixes the quasiparticle energy. We use half its principal
argument as the rotation angle, so the sine of the doubled angle has the sign
of the imaginary part of the bond coefficient. At zero energy we take the identity
rotation. On the negative real axis the rotation exchanges particles and holes.

## ii. Key results

- `dispersion_mul_cos_two_mul_bogoliubovAngle` recovers the normal energy.
- `dispersion_mul_sin_two_mul_bogoliubovAngle` recovers the pairing energy.
- `cos_bogoliubovAngle_mul_sin_oppositeMode` handles the branch cut in the rotation.

## iii. Table of contents

- A. Rotation angle
- B. Opposite momenta

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (54) and (55), <https://arxiv.org/pdf/2009.09208#page=14> and
  <https://arxiv.org/pdf/2009.09208#page=15>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) {n : ℕ}

/-! ## A. Rotation angle -/

/-- Angle mixing a momentum fermion with the hole at opposite momentum.
The principal argument convention gives zero at a gapless mode. -/
def bogoliubovAngle (k : Fin (n + 1)) : ℝ :=
  Complex.arg ((C.fieldRatio : ℂ) - b.translationPhase k) / 2

/-- The Bogoliubov rotation is trivial for a zero-energy mode. -/
lemma bogoliubovAngle_eq_zero_of_dispersion_eq_zero (k : Fin (n + 1))
    (h : C.dispersion (b.momentum n k) = 0) : C.bogoliubovAngle b k = 0 := by
  rw [C.dispersion_momentum_eq] at h
  have hz := norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_pos (by norm_num) C.exchangeEnergy_pos).ne')
  simp [bogoliubovAngle, hz]

/-- The projection of the dispersion onto the normal component gives the field
energy shifted by hopping. -/
lemma dispersion_mul_cos_two_mul_bogoliubovAngle (k : Fin (n + 1)) :
    C.dispersion (b.momentum n k) * cos (2 * C.bogoliubovAngle b k) =
      2 * C.exchangeEnergy * (C.fieldRatio - cos (b.momentum n k)) := by
  rw [C.dispersion_momentum_eq, bogoliubovAngle,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_assoc, Complex.norm_mul_cos_arg]
  simp [b.translationPhase_re]

/-- The projection of the dispersion onto the pairing component is proportional to
minus the sine of momentum. -/
lemma dispersion_mul_sin_two_mul_bogoliubovAngle (k : Fin (n + 1)) :
    C.dispersion (b.momentum n k) * sin (2 * C.bogoliubovAngle b k) =
      2 * C.exchangeEnergy * -sin (b.momentum n k) := by
  rw [C.dispersion_momentum_eq, bogoliubovAngle,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_assoc, Complex.norm_mul_sin_arg]
  simp [b.translationPhase_im]

/-! ## B. Opposite momenta -/

/-- Opposite momenta have opposite rotation angles except at the particle-hole
exchange angle. -/
lemma bogoliubovAngle_oppositeMode (k : Fin (n + 1)) :
    C.bogoliubovAngle b (b.oppositeMode k) =
      if C.bogoliubovAngle b k = π / 2 then π / 2 else -C.bogoliubovAngle b k := by
  rw [bogoliubovAngle, b.translationPhase_oppositeMode, Complex.star_def,
    ← Complex.conj_ofReal C.fieldRatio,
    ← map_sub, Complex.arg_conj]
  simp [bogoliubovAngle, apply_ite (fun x : ℝ => x / 2), neg_div]

/-- The particle amplitude of the Bogoliubov rotation is even under momentum reversal. -/
lemma cos_bogoliubovAngle_oppositeMode (k : Fin (n + 1)) :
    cos (C.bogoliubovAngle b (b.oppositeMode k)) = cos (C.bogoliubovAngle b k) := by
  rw [C.bogoliubovAngle_oppositeMode]
  split <;> simp_all

/-- The hole probability of the Bogoliubov rotation is even under momentum reversal. -/
lemma sin_bogoliubovAngle_oppositeMode_sq (k : Fin (n + 1)) :
    sin (C.bogoliubovAngle b (b.oppositeMode k)) ^ 2 = sin (C.bogoliubovAngle b k) ^ 2 := by
  rw [C.bogoliubovAngle_oppositeMode]
  split <;> simp_all

/-- The mixed particle-hole amplitude of the Bogoliubov rotation changes sign under
momentum reversal even at the branch cut of the Bogoliubov angle. -/
lemma cos_bogoliubovAngle_mul_sin_oppositeMode (k : Fin (n + 1)) :
    cos (C.bogoliubovAngle b k) * sin (C.bogoliubovAngle b (b.oppositeMode k)) =
      -(cos (C.bogoliubovAngle b k) * sin (C.bogoliubovAngle b k)) := by
  rw [C.bogoliubovAngle_oppositeMode]
  split <;> simp_all

end Physlib.CondensedMatter.TransverseFieldIsingChain
