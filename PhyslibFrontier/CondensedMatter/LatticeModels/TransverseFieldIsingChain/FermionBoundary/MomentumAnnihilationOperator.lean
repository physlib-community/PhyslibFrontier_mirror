/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.AnnihilationOperator
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.FermionBoundary.OppositeMode

/-!
# Momentum fermions of the transverse-field Ising chain

## i. Overview

The Fourier transform uses the momentum grid selected by the fermion boundary sign.
The operators act on the full Fock space because a single fermion changes parity.

## ii. Key results

- `annihilationOperator_eq_sum` recovers the site fermions.
- `momentumAnnihilationOperator_star_anticommutation` gives the mixed canonical relation.

## iii. Table of contents

- A. Fourier transform and inversion
- B. Canonical anticommutation relations
- C. Total parity

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary

open QuantumMechanics FermionicFockSpace

variable (b : FermionBoundary) {n : ℕ}

/-! ## A. Fourier transform and inversion -/

/-- Annihilation operator for fermion momentum mode `k` on the ring. -/
def momentumAnnihilationOperator (k : Fin (n + 1)) :=
  ∑ j, star (b.fourierKernel k j) • annihilationOperator j

/-- Momentum creation is the plane-wave superposition of site creation operators. -/
lemma star_momentumAnnihilationOperator (k : Fin (n + 1)) :
    star (b.momentumAnnihilationOperator k) =
      ∑ j, b.fourierKernel k j • star (annihilationOperator j) := by
  simp only [momentumAnnihilationOperator, star_sum, star_smul, star_star]

/-- The inverse Fourier transform recovers the site annihilation operator. -/
lemma annihilationOperator_eq_sum (i : Fin (n + 1)) :
    annihilationOperator i = ∑ k, b.fourierKernel k i • b.momentumAnnihilationOperator k := by
  simp only [momentumAnnihilationOperator, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, fourierKernel_completeness]
  simp [ite_smul]

/-- The conjugate inverse transform recovers the site creation operator. -/
lemma star_annihilationOperator_eq_sum (i : Fin (n + 1)) :
    star (annihilationOperator i) =
      ∑ k, star (b.fourierKernel k i) • star (b.momentumAnnihilationOperator k) := by
  simpa only [star_sum, star_smul] using congrArg star (b.annihilationOperator_eq_sum i)

/-- The Fourier component of the skew Majorana combines creation and annihilation
at opposite momenta. -/
lemma sum_fourierKernel_smul_skewMajorana (k : Fin (n + 1)) :
    ∑ j, b.fourierKernel k j • skewMajorana j =
      star (b.momentumAnnihilationOperator k) -
        b.momentumAnnihilationOperator (b.oppositeMode k) := by
  rw [star_momentumAnnihilationOperator]
  simp only [skewMajorana_eq_star_sub_annihilationOperator, smul_sub, Finset.sum_sub_distrib,
    momentumAnnihilationOperator, fourierKernel_oppositeMode,
    star_star]

/-- The inverse Fourier transform of the Majorana modes recovers the site Majorana. -/
lemma majoranaOperator_eq_sum (j : Fin (n + 1)) :
    majoranaOperator j = ∑ k, b.fourierKernel k j •
      (star (b.momentumAnnihilationOperator (b.oppositeMode k)) +
        b.momentumAnnihilationOperator k) := by
  rw [majoranaOperator_eq_star_add_annihilationOperator, b.star_annihilationOperator_eq_sum,
    b.annihilationOperator_eq_sum]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  rw [← b.sum_oppositeMode (fun k => star (b.fourierKernel k j) •
    star (b.momentumAnnihilationOperator k))]
  simp only [fourierKernel_oppositeMode, star_star]

/-- The Fourier transform preserves the total fermion number. -/
lemma sum_star_mul_momentumAnnihilationOperator :
    ∑ k : Fin (n + 1), star (b.momentumAnnihilationOperator k) *
      b.momentumAnnihilationOperator k =
      ∑ i : Fin (n + 1), star (annihilationOperator i) * annihilationOperator i := by
  simp only [star_momentumAnnihilationOperator, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_smul_comm, ← Finset.mul_sum, ← annihilationOperator_eq_sum]

/-! ## B. Canonical anticommutation relations -/

/-- Momentum annihilation anticommutes with site annihilation. -/
lemma momentumAnnihilationOperator_anticommutation_site (k j : Fin (n + 1)) :
    b.momentumAnnihilationOperator k * annihilationOperator j +
      annihilationOperator j * b.momentumAnnihilationOperator k = 0 := by
  simp only [momentumAnnihilationOperator, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add,
    annihilationOperator_anticommutation, smul_zero, Finset.sum_const_zero]

/-- The anticommutator of momentum annihilation and site creation gives the conjugate
plane-wave amplitude. -/
lemma momentumAnnihilationOperator_star_anticommutation_site (k j : Fin (n + 1)) :
    b.momentumAnnihilationOperator k * star (annihilationOperator j) +
      star (annihilationOperator j) * b.momentumAnnihilationOperator k =
        star (b.fourierKernel k j) • 1 := by
  simp only [momentumAnnihilationOperator, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add,
    annihilationOperator_star_anticommutation]
  simp [smul_ite]

/-- Momentum annihilation operators anticommute. -/
lemma momentumAnnihilationOperator_anticommutation (k l : Fin (n + 1)) :
    b.momentumAnnihilationOperator k * b.momentumAnnihilationOperator l +
      b.momentumAnnihilationOperator l * b.momentumAnnihilationOperator k = 0 := by
  rw [momentumAnnihilationOperator.eq_def b l]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, momentumAnnihilationOperator_anticommutation_site,
    smul_zero, Finset.sum_const_zero]

/-- Momentum creation operators anticommute. -/
lemma star_momentumAnnihilationOperator_anticommutation (k l : Fin (n + 1)) :
    star (b.momentumAnnihilationOperator k) * star (b.momentumAnnihilationOperator l) +
      star (b.momentumAnnihilationOperator l) * star (b.momentumAnnihilationOperator k) = 0 := by
  simpa only [star_add, star_mul, star_zero] using
    congrArg star (b.momentumAnnihilationOperator_anticommutation l k)

/-- The mixed momentum anticommutator is the identity for equal modes and zero otherwise. -/
lemma momentumAnnihilationOperator_star_anticommutation (k l : Fin (n + 1)) :
    b.momentumAnnihilationOperator k * star (b.momentumAnnihilationOperator l) +
      star (b.momentumAnnihilationOperator l) * b.momentumAnnihilationOperator k =
        if k = l then 1 else 0 := by
  rw [star_momentumAnnihilationOperator]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, momentumAnnihilationOperator_star_anticommutation_site,
    smul_smul, ← Finset.sum_smul, mul_comm (b.fourierKernel l _), fourierKernel_orthogonality]
  simp [ite_smul]

/-! ## C. Total parity -/

/-- Annihilating a momentum fermion reverses total spin parity. -/
lemma spinParity_mul_momentumAnnihilationOperator (k : Fin (n + 1)) :
    spinParity Finset.univ * b.momentumAnnihilationOperator k =
      -(b.momentumAnnihilationOperator k * spinParity Finset.univ) := by
  simp only [momentumAnnihilationOperator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, spinParity_mul_annihilationOperator, smul_neg, Finset.sum_neg_distrib]

/-- Creating a momentum fermion reverses total spin parity. -/
lemma spinParity_mul_star_momentumAnnihilationOperator (k : Fin (n + 1)) :
    spinParity Finset.univ * star (b.momentumAnnihilationOperator k) =
      -(star (b.momentumAnnihilationOperator k) * spinParity Finset.univ) := by
  simp only [star_momentumAnnihilationOperator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, spinParity_mul_star_annihilationOperator, smul_neg, Finset.sum_neg_distrib]

end Physlib.CondensedMatter.TransverseFieldIsingChain.FermionBoundary
