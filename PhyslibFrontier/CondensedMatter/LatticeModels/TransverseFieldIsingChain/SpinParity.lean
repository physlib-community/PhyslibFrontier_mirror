/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.TransverseFieldIsingChain.SpinParitySign
public import PhyslibFrontier.QuantumMechanics.HilbertSpaces.FermionicFockSpace.MajoranaOperator

/-!
# Spin parity in the transverse basis

## i. Overview

Identify the product basis of the chain with occupation states. A site is occupied
when its spin points along negative x. Thus the transverse Pauli matrix measures
local parity.

## ii. Key results

- `spinParity_mul_self` shows that regional spin parity squares to the identity.

## iii. Table of contents

- A. Transverse spin parity

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eq. (27), with x and z exchanged, <https://arxiv.org/pdf/2009.09208#page=10>.
  [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open QuantumMechanics FermionicFockSpace
open scoped InnerProductSpace

variable {n : ℕ}

/-! ## A. Transverse spin parity -/

/-- Parity of the number of negative transverse spins in a region of the chain. -/
def spinParity (R : Finset (Fin n)) :
    FermionicFockSpace (Fin n) →L[ℂ] FermionicFockSpace (Fin n) :=
  LinearIsometry.toContinuousLinearMap <| LinearMap.isometryOfInner
    { toFun ψ := ⟨fun S => spinParitySign R S * ψ S, by
        apply (memℓp_gen_iff (by simp)).2
        simpa [spinParitySign_eq] using (memℓp_gen_iff (by simp)).1 (lp.memℓp ψ)⟩
      map_add' ψ φ := by ext S; exact mul_add _ _ _
      map_smul' c ψ := by ext S; simp [mul_left_comm] }
    fun ψ φ => by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun S => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, lp.coe_mk, RCLike.inner_apply, map_mul,
        spinParitySign_eq, map_pow, map_neg, map_one]
      rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

lemma spinParity_apply (R : Finset (Fin n)) (ψ : FermionicFockSpace (Fin n)) (S : Finset (Fin n)) :
    spinParity R ψ S = spinParitySign R S * ψ S := rfl

@[simp]
lemma star_spinParity (R : Finset (Fin n)) : star (spinParity R) = spinParity R := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ => ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun S => ?_
  simp [spinParity_apply, spinParitySign_eq, mul_assoc, mul_left_comm]

lemma spinParity_mul_self (R : Finset (Fin n)) : spinParity R * spinParity R = 1 := by
  ext ψ S
  simp [spinParity_apply, spinParitySign_eq, ← mul_assoc, ← mul_pow]

/-- The Majorana operator reverses total spin parity. -/
lemma spinParity_mul_majoranaOperator (i : Fin n) :
    spinParity Finset.univ * majoranaOperator i =
      -(majoranaOperator i * spinParity Finset.univ) := by
  ext ψ S
  simp [spinParity_apply, majoranaOperator_apply]
  rw [spinParitySign_symmDiff (Finset.mem_univ i)]
  ring

end Physlib.CondensedMatter.TransverseFieldIsingChain
