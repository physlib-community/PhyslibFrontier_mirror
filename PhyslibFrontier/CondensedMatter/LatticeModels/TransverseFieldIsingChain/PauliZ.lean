/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.SpinParity

/-!
# Longitudinal Pauli spins in the transverse basis

## i. Overview

The longitudinal Pauli matrix toggles occupation without a Jordan–Wigner sign.

## ii. Key results

- `spinParity_commute_pauliZ_mul_pauliZ` gives parity conservation for a pair of flips.

## iii. Table of contents

- A. Longitudinal spin flips

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eq. (27), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=10>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace
open scoped symmDiff

/-! ## A. Longitudinal spin flips -/

variable {n : ℕ}

/-- The longitudinal Pauli operator flips one transverse spin. -/
def pauliZ (i : Fin n) : FermionicFockSpace (Fin n) →L[ℂ] FermionicFockSpace (Fin n) :=
  LinearIsometry.toContinuousLinearMap <| LinearMap.isometryOfInner
    { toFun ψ := ⟨fun S => ψ (S ∆ {i}), by
        refine (memℓp_gen_iff (by simp)).2 ?_
        exact ((memℓp_gen_iff (by simp)).1 (lp.memℓp ψ)).comp_injective
          (symmDiff_left_injective ({i} : Finset (Fin n)))⟩
      map_add' ψ φ := rfl
      map_smul' c ψ := rfl }
    fun ψ φ => by
      rw [inner_eq_tsum_symmDiff i ψ φ, lp.inner_eq_tsum]
      rfl

lemma pauliZ_apply (i : Fin n) (ψ : FermionicFockSpace (Fin n)) (S : Finset (Fin n)) :
    pauliZ i ψ S = ψ (S ∆ {i}) := rfl

@[simp]
lemma star_pauliZ (i : Fin n) : star (pauliZ i) = pauliZ i := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ => ?_).symm
  rw [inner_eq_tsum_symmDiff i, lp.inner_eq_tsum]
  simp [pauliZ_apply]

lemma pauliZ_mul_self (i : Fin n) : pauliZ i * pauliZ i = 1 := by
  ext ψ S
  simp [pauliZ_apply]

lemma pauliZ_commute (i j : Fin n) : Commute (pauliZ i) (pauliZ j) := by
  show pauliZ i * pauliZ j = pauliZ j * pauliZ i
  ext ψ S
  simp [pauliZ_apply, symmDiff_right_comm S {i} {j}]

/-- Flipping a spin in a region reverses the region's parity. -/
lemma spinParity_mul_pauliZ {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    spinParity R * pauliZ i = -(pauliZ i * spinParity R) := by
  ext ψ S
  simp [spinParity_apply, pauliZ_apply]
  by_cases h : i ∈ S
  · have e : S ∩ R = insert i ((S ∆ {i}) ∩ R) := by
      ext; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_symmDiff,
        Finset.mem_singleton]; grind
    rw [e, Finset.card_insert_of_notMem (by simp [Finset.mem_symmDiff, h]), pow_succ]
    ring
  · have e : (S ∆ {i}) ∩ R = insert i (S ∩ R) := by
      ext; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_symmDiff,
        Finset.mem_singleton]; grind
    rw [e, Finset.card_insert_of_notMem (by simp [h]), pow_succ]
    ring

/-- Each Ising exchange bond preserves total transverse spin parity. -/
lemma spinParity_commute_pauliZ_mul_pauliZ (i j : Fin n) :
    Commute (spinParity Finset.univ) (pauliZ i * pauliZ j) := by
  show spinParity Finset.univ * _ = _ * spinParity Finset.univ
  rw [← mul_assoc, spinParity_mul_pauliZ (Finset.mem_univ i), neg_mul, mul_assoc,
    spinParity_mul_pauliZ (Finset.mem_univ j), mul_neg, neg_neg, mul_assoc]

/-- The Majorana spin flip carries the parity string of all earlier sites. -/
lemma majoranaOperator_eq_spinParity_mul_pauliZ (i : Fin n) :
    majoranaOperator i = spinParity (Finset.Iio i) * pauliZ i := by
  ext ψ S
  have h : S ∩ Finset.Iio i = S.filter (· < i) := by ext; simp
  simp [majoranaOperator_apply, spinParity_apply, pauliZ_apply, h, jordanWignerSign]

end Physlib.CondensedMatter.TransverseFieldIsingChain
