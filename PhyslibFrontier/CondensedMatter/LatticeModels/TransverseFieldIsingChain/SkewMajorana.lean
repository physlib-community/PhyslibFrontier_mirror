/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.PauliX
public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.PauliZ

/-!
# Majorana bonds of the transverse-field Ising chain

## i. Overview

The first Majorana is the sum of creation and annihilation operators. We use the
skew-adjoint convention for its partner (creation minus annihilation). Their strings
cancel on internal bonds. Between the last and first sites the remaining string
gives minus the total
parity, so even states require antiperiodic fermions and odd states periodic fermions.

## ii. Key results

- `skewMajorana_last_mul_majoranaOperator_zero` gives the parity factor on the closing bond.

## iii. Table of contents

- A. Jordan–Wigner strings and bonds
- B. Majorana anticommutation relations

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (36) and (37), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=12>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace
open scoped symmDiff

/-! ## A. Jordan–Wigner strings and bonds -/

variable {n : ℕ}

/-- The skew-adjoint Majorana operator at a site, given by creation minus annihilation. -/
def skewMajorana (i : Fin n) := majoranaOperator i * pauliX i

/-- The transverse field couples the two Majoranas at each site. -/
lemma majoranaOperator_mul_skewMajorana (i : Fin n) :
    majoranaOperator i * skewMajorana i = pauliX i := by
  rw [skewMajorana, ← mul_assoc, majoranaOperator_mul_self, one_mul]

lemma skewMajorana_eq_pauliZ_mul_spinParity (i : Fin n) :
    skewMajorana i = pauliZ i * spinParity (Finset.Iic i) := by
  ext ψ S
  simp [skewMajorana, majoranaOperator_apply, pauliX_apply, spinParity_apply,
    spinParitySign_eq, pauliZ_apply]
  have h := jordanWignerSign_symmDiff_of_le (le_refl i) S
  rw [← h, jordanWignerSign]
  generalize S ∆ {i} = T
  by_cases hi : i ∈ T
  · have e : T ∩ Finset.Iic i = insert i (T.filter (· < i)) := by
      ext; simp; grind
    rw [e, Finset.card_insert_of_notMem (by simp), pow_succ]
    simp [hi]
  · have e : T ∩ Finset.Iic i = T.filter (· < i) := by ext; simp; grind
    simp [e, hi]

/-- The Majorana operator defined as creation minus annihilation is skew-adjoint. -/
lemma star_skewMajorana (i : Fin n) : star (skewMajorana i) = -skewMajorana i := by
  rw [skewMajorana_eq_pauliZ_mul_spinParity, star_mul, star_spinParity, star_pauliZ,
    spinParity_mul_pauliZ (Finset.mem_Iic.mpr le_rfl)]

/-- An internal exchange bond couples Majoranas on adjacent sites. -/
lemma skewMajorana_mul_majoranaOperator_succ (i : Fin n) :
    skewMajorana i.castSucc * majoranaOperator i.succ = pauliZ i.castSucc * pauliZ i.succ := by
  have h : Finset.Iic i.castSucc = Finset.Iio i.succ := by
    ext j
    rw [Finset.mem_Iic, Finset.mem_Iio]
    simp [Fin.le_def, Fin.lt_def]
  rw [skewMajorana_eq_pauliZ_mul_spinParity, majoranaOperator_eq_spinParity_mul_pauliZ,
    h, mul_assoc, ← mul_assoc (spinParity _), spinParity_mul_self, one_mul]

/-- The Majorana bond between the last and first sites of the ring differs from the spin bond
by a factor of minus total spin parity. -/
lemma skewMajorana_last_mul_majoranaOperator_zero (n : ℕ) :
    skewMajorana (Fin.last n) * majoranaOperator 0 =
      -(pauliZ (Fin.last n) * pauliZ 0 * spinParity Finset.univ) := by
  have h : Finset.Iic (Fin.last n) = Finset.univ := by ext; simp [Fin.le_last]
  have h₀ : majoranaOperator (0 : Fin (n + 1)) = pauliZ 0 := by
    ext ψ S
    simp [majoranaOperator_apply, jordanWignerSign, pauliZ_apply]
  rw [skewMajorana_eq_pauliZ_mul_spinParity, h, h₀, mul_assoc,
    spinParity_mul_pauliZ (Finset.mem_univ _), mul_neg, mul_assoc]

/-! ## B. Majorana anticommutation relations -/

lemma skewMajorana_mul_majoranaOperator (i : Fin n) :
    skewMajorana i * majoranaOperator i = -pauliX i := by
  have h := congrArg star (majoranaOperator_mul_skewMajorana i)
  rw [star_mul, star_skewMajorana, star_majoranaOperator, neg_mul, pauliX,
    star_spinParity] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The skew-adjoint Majorana at each site squares to minus the identity. -/
lemma skewMajorana_mul_self (i : Fin n) : skewMajorana i * skewMajorana i = -1 := by
  conv => rhs; rw [← spinParity_mul_self ({i} : Finset (Fin n))]
  calc
    _ = skewMajorana i * (majoranaOperator i * pauliX i) := rfl
    _ = _ := by rw [← mul_assoc, skewMajorana_mul_majoranaOperator, neg_mul]; rfl

/-- A self-adjoint Majorana and a skew-adjoint Majorana anticommute even at the same site. -/
lemma skewMajorana_majoranaOperator_anticommutation (i j : Fin n) :
    skewMajorana i * majoranaOperator j + majoranaOperator j * skewMajorana i = 0 := by
  by_cases h : i = j
  · subst j
    rw [skewMajorana_mul_majoranaOperator, majoranaOperator_mul_skewMajorana, neg_add_cancel]
  rw [skewMajorana, mul_assoc, (pauliX_commute_majoranaOperator h).eq,
    ← mul_assoc, ← mul_assoc, ← add_mul, majoranaOperator_anticommutation, ite_eq_right h, zero_mul]

/-- The anticommutator of two skew-adjoint Majoranas is minus twice the site delta. -/
lemma skewMajorana_anticommutation (i j : Fin n) :
    skewMajorana i * skewMajorana j + skewMajorana j * skewMajorana i =
      if i = j then -2 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, skewMajorana_mul_self, ← neg_add, one_add_one_eq_two]
  have hc : Commute (pauliX j) (skewMajorana i) :=
    (pauliX_commute_majoranaOperator (Ne.symm h)).mul_right (spinParity_commute_pauliX {j} i)
  calc
    _ = (skewMajorana i * majoranaOperator j + majoranaOperator j * skewMajorana i) *
        pauliX j := by
      rw [add_mul, mul_assoc, mul_assoc, ← hc.eq, ← mul_assoc (majoranaOperator j)]
      rfl
    _ = _ := by rw [skewMajorana_majoranaOperator_anticommutation, zero_mul, ite_eq_right h]

lemma skewMajorana_occupationState (i : Fin n) (S : Finset (Fin n)) :
    skewMajorana i (occupationState S) =
      (if i ∈ S then (-1 : ℂ) else 1) • majoranaOperator i (occupationState S) := by
  have h : pauliX i (occupationState S) =
      (if i ∈ S then (-1 : ℂ) else 1) • occupationState S := by
    ext T
    by_cases hi : i ∈ S <;> by_cases ht : T = S <;>
      simp [pauliX_apply, occupationState_apply, ht, hi]
  by_cases hi : i ∈ S <;> simp [skewMajorana, h, hi]

end Physlib.CondensedMatter.TransverseFieldIsingChain
