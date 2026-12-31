/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.BogoliubovAngle
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.MomentumAnnihilationOperator

/-!
# Bogoliubov fermions of the transverse-field Ising chain

## i. Overview

The Bogoliubov rotation mixes a particle with a hole of opposite momentum.
We keep the hole phase explicit. At a particle-hole exchange the two opposite
angles need not be negatives, but the mixed amplitude still changes sign.
The canonical relations hold on the entire grid, including self-opposite modes.

## ii. Key results

- `bogoliubovAnnihilationOperator_anticommutation` gives the cancellation of mixed amplitudes.
- `bogoliubovAnnihilationOperator_star_anticommutation` gives canonical normalization.
- `momentumAnnihilationOperator_eq_bogoliubovAnnihilationOperator` inverts the rotation.

## iii. Table of contents

- A. Particle-hole rotation
- B. Canonical anticommutation relations
- C. Inverse rotation
- D. Total parity
## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (54) and (55), <https://arxiv.org/pdf/2009.09208#page=14> and
  <https://arxiv.org/pdf/2009.09208#page=15>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real

variable (C : TransverseFieldIsingChain) (b : FermionBoundary) {n : ℕ}

/-! ## A. Particle-hole rotation -/

/-- Annihilation of an Ising quasiparticle in momentum mode `k`. -/
def bogoliubovAnnihilationOperator (k : Fin (n + 1)) :=
  cos (C.bogoliubovAngle b k) • b.momentumAnnihilationOperator k +
    sin (C.bogoliubovAngle b k) • Complex.I •
      star (b.momentumAnnihilationOperator (b.oppositeMode k))

/-- Quasiparticle creation mixes particle creation with annihilation at opposite momentum. -/
lemma star_bogoliubovAnnihilationOperator (k : Fin (n + 1)) :
    star (C.bogoliubovAnnihilationOperator b k) =
      cos (C.bogoliubovAngle b k) • star (b.momentumAnnihilationOperator k) -
        sin (C.bogoliubovAngle b k) • Complex.I •
          b.momentumAnnihilationOperator (b.oppositeMode k) := by
  simp [bogoliubovAnnihilationOperator, star_smul, sub_eq_add_neg]

/-- A zero-energy quasiparticle coincides with the original momentum fermion. -/
lemma bogoliubovAnnihilationOperator_of_dispersion_eq_zero (k : Fin (n + 1))
    (h : C.dispersion (b.momentum n k) = 0) :
    C.bogoliubovAnnihilationOperator b k = b.momentumAnnihilationOperator k := by
  simp [bogoliubovAnnihilationOperator, C.bogoliubovAngle_eq_zero_of_dispersion_eq_zero b k h]

/-- At a Bogoliubov angle of `π / 2`, quasiparticle annihilation creates a fermion
of opposite momentum. -/
lemma bogoliubovAnnihilationOperator_of_bogoliubovAngle_eq_pi_div_two (k : Fin (n + 1))
    (h : C.bogoliubovAngle b k = π / 2) :
    C.bogoliubovAnnihilationOperator b k =
      Complex.I • star (b.momentumAnnihilationOperator (b.oppositeMode k)) := by
  simp [bogoliubovAnnihilationOperator, h]

/-! ## B. Canonical anticommutation relations -/

/-- The anticommutator of quasiparticle annihilation with momentum fermion annihilation
gives the hole amplitude at opposite momentum and vanishes otherwise. -/
lemma bogoliubovAnnihilationOperator_anticommutation_momentumAnnihilationOperator
    (k l : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * b.momentumAnnihilationOperator l +
      b.momentumAnnihilationOperator l * C.bogoliubovAnnihilationOperator b k =
        sin (C.bogoliubovAngle b k) • Complex.I • (if l = b.oppositeMode k then 1 else 0) := by
  simp only [bogoliubovAnnihilationOperator, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [add_add_add_comm, ← smul_add, b.momentumAnnihilationOperator_anticommutation,
    smul_zero, zero_add, ← smul_add, ← smul_add, add_comm (star _ * _),
    b.momentumAnnihilationOperator_star_anticommutation]

/-- The anticommutator of quasiparticle annihilation with momentum fermion creation
gives the particle amplitude at equal momenta and vanishes otherwise. -/
lemma bogoliubovAnnihilationOperator_anticommutation_star_momentumAnnihilationOperator
    (k l : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * star (b.momentumAnnihilationOperator l) +
      star (b.momentumAnnihilationOperator l) * C.bogoliubovAnnihilationOperator b k =
        cos (C.bogoliubovAngle b k) • (if k = l then 1 else 0) := by
  simp only [bogoliubovAnnihilationOperator, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [add_add_add_comm, ← smul_add, b.momentumAnnihilationOperator_star_anticommutation,
    ← smul_add, ← smul_add, b.star_momentumAnnihilationOperator_anticommutation,
    smul_zero, smul_zero, add_zero]

/-- Quasiparticle annihilation operators anticommute on the periodic and antiperiodic
momentum grids. -/
lemma bogoliubovAnnihilationOperator_anticommutation (k l : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * C.bogoliubovAnnihilationOperator b l +
      C.bogoliubovAnnihilationOperator b l * C.bogoliubovAnnihilationOperator b k = 0 := by
  rw [bogoliubovAnnihilationOperator.eq_def C b l]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [add_add_add_comm, ← smul_add,
    C.bogoliubovAnnihilationOperator_anticommutation_momentumAnnihilationOperator,
    ← smul_add, ← smul_add,
    C.bogoliubovAnnihilationOperator_anticommutation_star_momentumAnnihilationOperator]
  by_cases h : l = b.oppositeMode k
  · subst l
    simp only [b.oppositeMode_oppositeMode, ite_true, C.cos_bogoliubovAngle_oppositeMode,
      smul_comm Complex.I (cos _), smul_smul, mul_comm (sin _) (cos _),
      C.cos_bogoliubovAngle_mul_sin_oppositeMode, neg_smul, add_neg_cancel]
  · have h' : k ≠ b.oppositeMode l := fun e => h (by simp [e])
    simp [h, h']

/-- Quasiparticle creation operators anticommute. -/
lemma star_bogoliubovAnnihilationOperator_anticommutation (k l : Fin (n + 1)) :
    star (C.bogoliubovAnnihilationOperator b k) * star (C.bogoliubovAnnihilationOperator b l) +
      star (C.bogoliubovAnnihilationOperator b l) * star (C.bogoliubovAnnihilationOperator b k) =
        0 := by
  simpa only [star_add, star_mul, star_zero] using
    congrArg star (C.bogoliubovAnnihilationOperator_anticommutation b l k)

/-- Quasiparticle annihilation and creation satisfy the canonical fermion relation. -/
lemma bogoliubovAnnihilationOperator_star_anticommutation (k l : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * star (C.bogoliubovAnnihilationOperator b l) +
      star (C.bogoliubovAnnihilationOperator b l) * C.bogoliubovAnnihilationOperator b k =
        if k = l then 1 else 0 := by
  rw [C.star_bogoliubovAnnihilationOperator]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  rw [sub_add_sub_comm, ← smul_add,
    C.bogoliubovAnnihilationOperator_anticommutation_star_momentumAnnihilationOperator,
    ← smul_add, ← smul_add,
    C.bogoliubovAnnihilationOperator_anticommutation_momentumAnnihilationOperator]
  by_cases h : k = l
  · subst l
    simp only [ite_true, smul_comm Complex.I (sin _), smul_smul, Complex.I_sq,
      neg_one_smul, smul_neg, sub_neg_eq_add, ← add_smul, ← sq, cos_sq_add_sin_sq, one_smul]
  · have h' : b.oppositeMode l ≠ b.oppositeMode k := fun e =>
      h (by simpa using (congrArg b.oppositeMode e).symm)
    simp [h, h']

/-- A quasiparticle mode cannot be emptied twice in succession. -/
lemma bogoliubovAnnihilationOperator_mul_self (k : Fin (n + 1)) :
    C.bogoliubovAnnihilationOperator b k * C.bogoliubovAnnihilationOperator b k = 0 := by
  have h := C.bogoliubovAnnihilationOperator_anticommutation b k k
  rw [← two_smul ℂ, smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-! ## C. Inverse rotation -/

/-- The inverse Bogoliubov rotation recovers momentum fermion annihilation from
quasiparticle annihilation at the same momentum and creation at the opposite momentum. -/
lemma momentumAnnihilationOperator_eq_bogoliubovAnnihilationOperator (k : Fin (n + 1)) :
    b.momentumAnnihilationOperator k =
      cos (C.bogoliubovAngle b k) • C.bogoliubovAnnihilationOperator b k +
        sin (C.bogoliubovAngle b (b.oppositeMode k)) • Complex.I •
          star (C.bogoliubovAnnihilationOperator b (b.oppositeMode k)) := by
  rw [C.star_bogoliubovAnnihilationOperator, bogoliubovAnnihilationOperator,
    b.oppositeMode_oppositeMode, C.cos_bogoliubovAngle_oppositeMode]
  simp only [smul_add, smul_sub, smul_comm Complex.I (cos _), smul_comm Complex.I (sin _),
    smul_smul, ← sq, Complex.I_sq, one_smul, smul_neg, sub_neg_eq_add,
    C.sin_bogoliubovAngle_oppositeMode_sq, mul_comm (sin _) (cos _),
    C.cos_bogoliubovAngle_mul_sin_oppositeMode, neg_smul]
  rw [add_assoc, ← add_assoc (_ • Complex.I • _), add_neg_cancel, zero_add, ← add_smul,
    cos_sq_add_sin_sq, one_smul]

/-! ## D. Total parity -/

/-- Quasiparticle annihilation reverses total spin parity. -/
lemma spinParity_mul_bogoliubovAnnihilationOperator (k : Fin (n + 1)) :
    spinParity Finset.univ * C.bogoliubovAnnihilationOperator b k =
      -(C.bogoliubovAnnihilationOperator b k * spinParity Finset.univ) := by
  simp only [bogoliubovAnnihilationOperator, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    b.spinParity_mul_momentumAnnihilationOperator,
    b.spinParity_mul_star_momentumAnnihilationOperator,
    smul_neg, neg_add]

/-- Quasiparticle creation reverses total spin parity. -/
lemma spinParity_mul_star_bogoliubovAnnihilationOperator (k : Fin (n + 1)) :
    spinParity Finset.univ * star (C.bogoliubovAnnihilationOperator b k) =
      -(star (C.bogoliubovAnnihilationOperator b k) * spinParity Finset.univ) := by
  simpa only [star_mul, star_spinParity, star_neg, neg_neg] using
    congrArg (fun x => -star x) (C.spinParity_mul_bogoliubovAnnihilationOperator b k).symm

end Physlib.CondensedMatter.TransverseFieldIsingChain
