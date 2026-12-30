/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.SkewMajorana
public import Mathlib.Tactic.Module

/-!
# Site fermions of the transverse-field Ising chain

## i. Overview

The two Majoranas at a site determine a fermion annihilation operator and its adjoint,
the creation operator. The Jordan–Wigner string supplies the sign on occupation states.

## ii. Key results

- `annihilationOperator_star_anticommutation` gives the mixed canonical relation.
- `pauliX_eq_one_sub_two_smul` relates the transverse spin to the fermion occupation.

## iii. Table of contents

- A. Site fermions and occupation states
- B. Canonical anticommutation relations
- C. Local occupation
- D. Fermion parity

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  section on the Jordan–Wigner transformation, <https://arxiv.org/pdf/2009.09208#page=12>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace
open scoped symmDiff

variable {n : ℕ}

/-! ## A. Site fermions and occupation states -/

/-- The Jordan–Wigner fermion annihilation operator at a site of the chain. -/
def annihilationOperator (i : Fin n) :=
  (2 : ℂ)⁻¹ • (majoranaOperator i - skewMajorana i)

/-- Creation is half the sum of the ordinary and skew-adjoint Majoranas. -/
lemma star_annihilationOperator (i : Fin n) :
    star (annihilationOperator i) = (2 : ℂ)⁻¹ • (majoranaOperator i + skewMajorana i) := by
  simp [annihilationOperator, star_skewMajorana]

lemma majoranaOperator_eq_star_add_annihilationOperator (i : Fin n) :
    majoranaOperator i = star (annihilationOperator i) + annihilationOperator i := by
  rw [star_annihilationOperator, annihilationOperator]
  module

lemma skewMajorana_eq_star_sub_annihilationOperator (i : Fin n) :
    skewMajorana i = star (annihilationOperator i) - annihilationOperator i := by
  rw [star_annihilationOperator, annihilationOperator]
  module

/-- Annihilation removes a fermion from an occupied site with the Jordan–Wigner sign. -/
lemma annihilationOperator_occupationState (i : Fin n) (S : Finset (Fin n)) :
    annihilationOperator i (occupationState S) =
      if i ∈ S then jordanWignerSign i S • occupationState (S.erase i) else 0 := by
  simp [annihilationOperator, skewMajorana_occupationState, majoranaOperator_occupationState]
  by_cases hi : i ∈ S
  · have h : S ∆ {i} = S.erase i := by ext; simp [Finset.mem_symmDiff]; grind
    rw [ite_eq_left hi, ite_eq_left hi, h]
    module
  · simp [hi]

/-- Creation fills an empty site with the Jordan–Wigner sign. -/
lemma star_annihilationOperator_occupationState (i : Fin n) (S : Finset (Fin n)) :
    star (annihilationOperator i) (occupationState S) =
      if i ∈ S then 0 else jordanWignerSign i S • occupationState (insert i S) := by
  simp [star_annihilationOperator, skewMajorana_occupationState, majoranaOperator_occupationState]
  by_cases hi : i ∈ S
  · simp [hi]
  · have h : S ∆ {i} = insert i S := by ext; simp [Finset.mem_symmDiff]; grind
    rw [ite_eq_right hi, ite_eq_right hi, h]
    module

/-! ## B. Canonical anticommutation relations -/

/-- Site annihilation operators anticommute. -/
lemma annihilationOperator_anticommutation (i j : Fin n) :
    annihilationOperator i * annihilationOperator j +
      annihilationOperator j * annihilationOperator i = 0 := by
  calc
    _ = (4 : ℂ)⁻¹ • ((majoranaOperator i * majoranaOperator j +
        majoranaOperator j * majoranaOperator i) +
        (skewMajorana i * skewMajorana j + skewMajorana j * skewMajorana i) -
        (skewMajorana i * majoranaOperator j + majoranaOperator j * skewMajorana i) -
        (skewMajorana j * majoranaOperator i + majoranaOperator i * skewMajorana j)) := by
      simp only [annihilationOperator, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      module
    _ = _ := by
      rw [majoranaOperator_anticommutation, skewMajorana_anticommutation,
        skewMajorana_majoranaOperator_anticommutation,
        skewMajorana_majoranaOperator_anticommutation]
      split <;> simp

/-- Site creation operators anticommute. -/
lemma star_annihilationOperator_anticommutation (i j : Fin n) :
    star (annihilationOperator i) * star (annihilationOperator j) +
      star (annihilationOperator j) * star (annihilationOperator i) = 0 := by
  simpa only [star_add, star_mul, star_zero] using
    congrArg star (annihilationOperator_anticommutation j i)

/-- The mixed fermion anticommutator is the site delta times the identity. -/
lemma annihilationOperator_star_anticommutation (i j : Fin n) :
    annihilationOperator i * star (annihilationOperator j) +
      star (annihilationOperator j) * annihilationOperator i = if i = j then 1 else 0 := by
  calc
    _ = (4 : ℂ)⁻¹ • ((majoranaOperator i * majoranaOperator j +
        majoranaOperator j * majoranaOperator i) -
        (skewMajorana i * skewMajorana j + skewMajorana j * skewMajorana i) -
        (skewMajorana i * majoranaOperator j + majoranaOperator j * skewMajorana i) +
        (skewMajorana j * majoranaOperator i + majoranaOperator i * skewMajorana j)) := by
      rw [star_annihilationOperator]
      simp only [annihilationOperator, smul_mul_assoc, mul_smul_comm,
        sub_mul, mul_sub, add_mul, mul_add]
      module
    _ = _ := by
      rw [majoranaOperator_anticommutation, skewMajorana_anticommutation,
        skewMajorana_majoranaOperator_anticommutation,
        skewMajorana_majoranaOperator_anticommutation]
      split
      · rw [← one_add_one_eq_two
          (R := FermionicFockSpace (Fin n) →L[ℂ] FermionicFockSpace (Fin n))]
        module
      · simp

/-! ## C. Local occupation -/

/-- The transverse spin is one minus twice the fermion occupation. -/
lemma pauliX_eq_one_sub_two_smul (i : Fin n) :
    pauliX i = 1 - (2 : ℂ) • (star (annihilationOperator i) * annihilationOperator i) := by
  rw [star_annihilationOperator, annihilationOperator, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_sub, mul_sub, majoranaOperator_mul_self, skewMajorana_mul_self,
    majoranaOperator_mul_skewMajorana, skewMajorana_mul_majoranaOperator]
  module

/-- A site cannot be emptied twice in succession. -/
lemma annihilationOperator_mul_self (i : Fin n) :
    annihilationOperator i * annihilationOperator i = 0 := by
  have h := annihilationOperator_anticommutation i i
  rw [← two_smul ℂ, smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- The local fermion occupation operator is idempotent. -/
lemma star_mul_annihilationOperator_idempotent (i : Fin n) :
    IsIdempotentElem (star (annihilationOperator i) * annihilationOperator i) := by
  have h := annihilationOperator_star_anticommutation i i
  rw [ite_eq_left rfl, ← eq_sub_iff_add_eq] at h
  show _ * _ = _
  rw [mul_assoc, ← mul_assoc (annihilationOperator i), h, sub_mul, one_mul, mul_assoc,
    annihilationOperator_mul_self, mul_zero, sub_zero]

/-! ## D. Fermion parity -/

/-- Annihilation reverses total spin parity. -/
lemma spinParity_mul_annihilationOperator (i : Fin n) :
    spinParity Finset.univ * annihilationOperator i =
      -(annihilationOperator i * spinParity Finset.univ) := by
  rw [annihilationOperator, skewMajorana, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    ← mul_assoc, spinParity_mul_majoranaOperator, neg_mul, mul_assoc,
    (spinParity_commute_pauliX Finset.univ i).eq, mul_assoc]
  module

/-- Creation reverses total spin parity. -/
lemma spinParity_mul_star_annihilationOperator (i : Fin n) :
    spinParity Finset.univ * star (annihilationOperator i) =
      -(star (annihilationOperator i) * spinParity Finset.univ) := by
  have h := congrArg star (spinParity_mul_annihilationOperator i)
  rw [star_mul, star_neg, star_mul, star_spinParity] at h
  rw [h, neg_neg]

end Physlib.CondensedMatter.TransverseFieldIsingChain
