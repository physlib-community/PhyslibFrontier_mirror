/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Data.Finset.Restrict
public import PhyslibFrontier.QuantumMechanics.PauliGroup.RegisterRepresentation
/-!

# Operators on a set of qubits of the register

## i. Overview

A general error on a register of qubits need not be a Pauli operator. What limits it is the set
of qubits it touches. An operator acts on a set `T` of qubits when it changes only the bits in `T`,
and its matrix elements do not depend on the other bits.

The Pauli operators supported on `T` span all operators on `T`. So a linear property that holds for
these Pauli operators holds for every error on the qubits in `T`. This is why it is enough to study
Pauli errors in quantum error correction.

## ii. Key results

- `PauliGroup.registerOperatorsOn` : the operators that act on a set of qubits.
- `PauliGroup.registerOperatorsOn_eq_span` : the Pauli operators supported on a set of qubits span
  the operators that act on it.
- `PauliGroup.mul_mem_registerOperatorsOn` : a product of operators acts on the union of their
  sets of qubits.

## iii. Table of contents

- A. Operators on a set of qubits
- B. Spanning by Pauli operators
- C. Adjoints and products

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B (the Pauli group and
  errors on qubits), <https://arxiv.org/pdf/1302.3428#page=8>. [ref: terhal2015]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 10.3.1
  (discretization of errors). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup

open Matrix Complex FiniteHilbertSpace
open scoped CStarAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T U : Finset ι}

/-!

## A. Operators on a set of qubits

-/

/-- The operators of the register that act only on the qubits in `T`. Their matrix elements vanish
between bit strings that differ outside `T`, and otherwise depend only on the bits in `T`. -/
def registerOperatorsOn (T : Finset ι) : Submodule ℂ 𝓑(𝓗[ι → ZMod 2]) where
  carrier := {A | ∃ M : Matrix (T → ZMod 2) (T → ZMod 2) ℂ, ∀ a b : ι → ZMod 2,
    toOperator.symm A a b = if ∀ j ∉ T, a j = b j then M (T.restrict a) (T.restrict b) else 0}
  add_mem' := by
    rintro A B ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, fun a b => ?_⟩
    rw [map_add, Matrix.add_apply, hM, hN, Matrix.add_apply, ite_add_ite, add_zero]
  zero_mem' := ⟨0, fun a b => by simp⟩
  smul_mem' := by
    rintro c A ⟨M, hM⟩
    refine ⟨c • M, fun a b => ?_⟩
    rw [map_smul, Matrix.smul_apply, hM, Matrix.smul_apply, smul_ite, smul_zero]

lemma mem_registerOperatorsOn_iff (A : 𝓑(𝓗[ι → ZMod 2])) :
    A ∈ registerOperatorsOn T ↔ ∃ M : Matrix (T → ZMod 2) (T → ZMod 2) ℂ, ∀ a b : ι → ZMod 2,
      toOperator.symm A a b =
        if ∀ j ∉ T, a j = b j then M (T.restrict a) (T.restrict b) else 0 :=
  Iff.rfl

/-!

## B. Spanning by Pauli operators

-/

/-- The matrix unit from the bits `t` to the bits `s` of the qubits in `T`, which changes nothing
outside `T`. -/
private def matrixUnitOn (T : Finset ι) (s t : T → ZMod 2) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun a b => if (∀ j ∉ T, a j = b j) ∧ T.restrict a = s ∧ T.restrict b = t then 1 else 0

/-- A Pauli operator supported on a set of qubits acts on that set. -/
lemma registerRepresentation_mem_registerOperatorsOn {p : PauliGroup ι} (hp : p.support ⊆ T) :
    (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2])) ∈ registerOperatorsOn T := by
  have h (j : ι) (hj : j ∉ T) := (notMem_support_iff p j).mp fun hm => hj (hp hm)
  refine ⟨Matrix.of fun s t => if s = t + T.restrict p.xPart then
      I ^ p.phaseExponent.val * (-1) ^ (T.restrict p.zPart ⬝ᵥ t).val else 0, fun a b => ?_⟩
  rw [coe_registerRepresentation, StarAlgEquiv.symm_apply_apply, toMatrix_apply,
    Finset.dotProduct_eq_restrict_dotProduct (fun j hj => (h j hj).2)]
  simp only [Finset.eq_add_iff_restrict_eq_add (fun j hj => (h j hj).1), Matrix.of_apply, ite_and]

/-- The matrix unit on the qubits in `T` is a combination of the Pauli operators supported on
`T`. -/
private lemma matrixUnitOn_eq_sum (s t : T → ZMod 2) :
    matrixUnitOn T s t = ((2 : ℂ) ^ T.card)⁻¹ •
      ∑ w : T → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ t).val •
        toMatrix (⟨0, Function.extend Subtype.val (s + t) 0, Function.extend Subtype.val w 0⟩ :
          PauliGroup ι) := by
  ext a b
  have hvanish (w : T → ZMod 2) {j : ι} (hj : j ∉ T) :
      Function.extend Subtype.val w 0 j = 0 := (Function.extend_val_apply' hj).trans rfl
  have hrestrict (w : T → ZMod 2) : T.restrict (Function.extend Subtype.val w 0) = w :=
    funext fun k => Function.extend_val_apply k.2
  have hchar (v : T → ZMod 2) :
      ∑ w : T → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ v).val = if v = 0 then (2 : ℂ) ^ T.card else 0 := by
    simpa [Matrix.trace, toMatrix_apply, dotProduct_comm v] using
      trace_toMatrix (⟨0, 0, v⟩ : PauliGroup T)
  have hsign : ∀ m n : ZMod 2, (-1 : ℂ) ^ m.val * (-1) ^ n.val = (-1) ^ (m + n).val :=
    fun m n => by rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]
  have hterm (w : T → ZMod 2) :
      (-1 : ℂ) ^ (w ⬝ᵥ t).val * toMatrix (⟨0, Function.extend Subtype.val (s + t) 0,
        Function.extend Subtype.val w 0⟩ : PauliGroup ι) a b =
      if a = b + Function.extend Subtype.val (s + t) 0 then
        (-1) ^ (w ⬝ᵥ (t + T.restrict b)).val else 0 := by
    simp only [toMatrix_apply, ZMod.val_zero, pow_zero, one_mul, mul_ite, mul_zero,
      Finset.dotProduct_eq_restrict_dotProduct (fun _ hj => hvanish w hj),
      hrestrict, hsign, ← dotProduct_add]
  have hzero : t + T.restrict b = 0 ↔ T.restrict b = t := by
    rw [add_comm, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  have hiff : ((∀ j ∉ T, a j = b j) ∧ T.restrict a = s ∧ T.restrict b = t) ↔
      a = b + Function.extend Subtype.val (s + t) 0 ∧ T.restrict b = t := by
    rw [Finset.eq_add_iff_restrict_eq_add (fun _ hj => hvanish _ hj), hrestrict, and_assoc]
    refine and_congr_right fun _ => and_congr_left fun hb => ?_
    rw [hb, add_left_comm, ZModModule.add_self, add_zero]
  simp only [matrixUnitOn, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    hterm]
  rw [if_congr hiff rfl rfl]
  by_cases ha : a = b + Function.extend Subtype.val (s + t) 0
  · simp only [ha, true_and, ↓reduceIte, hchar, hzero]
    split_ifs <;> simp
  · simp [ha]

/-- The matrix unit on the qubits in `T` is a combination of Pauli operators supported on `T`. -/
private lemma toOperator_matrixUnitOn_mem_span (s t : T → ZMod 2) :
    toOperator (matrixUnitOn T s t) ∈
      Submodule.span ℂ ((fun p => (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2]))) ''
        {p | p.support ⊆ T}) := by
  rw [matrixUnitOn_eq_sum, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => ?_)
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨0, Function.extend Subtype.val (s + t) 0, Function.extend Subtype.val w 0⟩,
      fun j hj => ?_, rfl⟩)
  by_contra h
  exact (mem_support_iff _ _).mp hj |>.elim (· ((Function.extend_val_apply' h).trans rfl))
    (· ((Function.extend_val_apply' h).trans rfl))

/-- The operators that act on a set of qubits are the linear combinations of the Pauli operators
supported on it. -/
lemma registerOperatorsOn_eq_span (T : Finset ι) :
    registerOperatorsOn T =
      Submodule.span ℂ ((fun p => (registerRepresentation p : 𝓑(𝓗[ι → ZMod 2]))) ''
        {p | p.support ⊆ T}) := by
  refine le_antisymm (fun A hA => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨M, hM⟩ := hA
    have hsum : toOperator.symm A = ∑ s, ∑ t, M s t • matrixUnitOn T s t := by
      ext a b
      simp [hM, matrixUnitOn, Matrix.sum_apply, ite_and]
    rw [← toOperator.apply_symm_apply A, hsum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (toOperator_matrixUnitOn_mem_span s t)
  · rintro _ ⟨p, hp, rfl⟩
    exact registerRepresentation_mem_registerOperatorsOn hp

/-!

## C. Adjoints and products

-/

/-- The adjoint of an operator on a set of qubits acts on the same set. -/
lemma star_mem_registerOperatorsOn {A : 𝓑(𝓗[ι → ZMod 2])} (hA : A ∈ registerOperatorsOn T) :
    star A ∈ registerOperatorsOn T := by
  obtain ⟨M, hM⟩ := hA
  refine ⟨Mᴴ, fun a b => ?_⟩
  rw [map_star, star_eq_conjTranspose, conjTranspose_apply, hM, conjTranspose_apply]
  by_cases h : ∀ j ∉ T, a j = b j
  · rw [ite_eq_left h, ite_eq_left fun j hj => (h j hj).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun j hj => (h' j hj).symm, star_zero]

/-- A product of operators on two sets of qubits acts on the union of the sets. -/
lemma mul_mem_registerOperatorsOn {A B : 𝓑(𝓗[ι → ZMod 2])} (hA : A ∈ registerOperatorsOn T)
    (hB : B ∈ registerOperatorsOn U) : A * B ∈ registerOperatorsOn (T ∪ U) := by
  rw [registerOperatorsOn_eq_span] at hA hB
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ registerOperatorsOn (T ∪ U))
    ?_ (fun _ _ => by rw [zero_mul]; exact zero_mem _)
    (fun _ _ => by rw [mul_zero]; exact zero_mem _)
    (fun _ _ _ _ _ _ h h' => by rw [add_mul]; exact add_mem h h')
    (fun _ _ _ _ _ _ h h' => by rw [mul_add]; exact add_mem h h')
    (fun c _ _ _ _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h)
    (fun c _ _ _ _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h) hA hB
  rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  dsimp only
  rw [← Submonoid.coe_mul, ← map_mul]
  exact registerRepresentation_mem_registerOperatorsOn
    ((support_mul_subset p q).trans (Finset.union_subset_union hp hq))

end QuantumMechanics.PauliGroup
