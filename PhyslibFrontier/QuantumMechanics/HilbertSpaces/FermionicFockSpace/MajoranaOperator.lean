/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PhyslibFrontier.QuantumMechanics.HilbertSpaces.FermionicFockSpace.Basic
public import PhyslibFrontier.QuantumMechanics.HilbertSpaces.FermionicFockSpace.JordanWignerSign
/-!

# Majorana operators on the fermionic Fock space

## i. Overview

The Majorana operator `γ_i` of mode `i` changes the occupation of that mode: it fills the mode if it
is empty and empties it if it is occupied. In terms of the creation and annihilation operators of
the mode it is `a_i† + a_i`. Only this sum is defined here, not the two operators separately.

Exchanging two fermions changes the sign of the state, so `γ_i` carries the Jordan–Wigner sign of
the mode (`FermionicFockSpace.jordanWignerSign`). This sign makes the Majorana operators of
different modes anticommute.

Each mode has a second Majorana operator, `i (a_i† - a_i)`, which is not treated here.

## ii. Key results

- `FermionicFockSpace.majoranaOperator` : the Majorana operator `γ_i = a_i† + a_i` of a mode.
- `FermionicFockSpace.majoranaOperator_occupationState` : its action on occupation number states.
- `FermionicFockSpace.star_majoranaOperator` : the Majorana operators are self-adjoint.
- `FermionicFockSpace.majoranaOperator_anticommutation` : `{γ_i, γ_j} = 2 δ_ij`.

## iii. Table of contents

- A. Majorana operators
- B. Self-adjointness and anticommutation relations

## iv. References

* A. Yu. Kitaev, Unpaired Majorana fermions in quantum wires, Phys.-Usp. 44 (2001), 131–136,
  Introduction, equations (1) and (2) (the two Majorana operators `a† + a` and
  `(a - a†) / i = i (a† - a)` of each mode, and their anticommutation relations),
  https://ar5iv.labs.arxiv.org/html/cond-mat/0010440#Sx1.E1. [ref: kitaev_2001]
* E. Majorana, Teoria simmetrica dell'elettrone e del positrone, Nuovo Cimento 14 (1937), 171–184,
  abstract (the theory of neutral fermions without separate antiparticles, after which the
  operators are named). https://doi.org/10.1007/BF02961314 [ref: majorana_1937]
* Wikipedia contributors, Majorana fermion, section Identities (the Majorana operators `f† + f` and
  `i (f† - f)` of a fermion mode, and the relations `{γ_i, γ_j} = 2 δ_ij`).
  <https://en.wikipedia.org/wiki/Majorana_fermion#Identities>. [ref: wikipedia_majorana_fermion]
* P. Jordan and E. Wigner, Über das Paulische Äquivalenzverbot, Z. Phys. 47 (1928), 631–651, the
  paper which introduced the Jordan–Wigner construction. https://doi.org/10.1007/BF01331938
  [ref: jordan_wigner_1928]
* Wikipedia contributors, Jordan–Wigner transformation, introduction (the construction was proposed
  by Jordan and Wigner in 1928).
  <https://en.wikipedia.org/wiki/Jordan%E2%80%93Wigner_transformation>.
  [ref: wikipedia_jordan_wigner_transformation]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.2 (the Jordan–Wigner construction),
  https://arxiv.org/pdf/math-ph/0511030#page=16, and Section 7.1 (the fields `a*(w) + a(w)` on the
  fermionic Fock space), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#S7.SS1.
  [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.FermionicFockSpace

open scoped symmDiff ENNReal InnerProductSpace

variable {ι : Type*} [LinearOrder ι]

/-!

## A. Majorana operators

-/

/-- The Majorana operator `γ_i = a_i† + a_i` of mode `i`. It acts on amplitudes by
`(γ_i ψ)(S) = ± ψ(S ∆ {i})`, where `S ∆ {i}` is `S` with the occupation of mode `i` changed and the
sign is the Jordan–Wigner sign. It preserves inner products of states. This is the first of the two
Majorana operators of a mode in Kitaev (2001), equation (1). -/
def majoranaOperator (i : ι) : FermionicFockSpace ι →L[ℂ] FermionicFockSpace ι :=
  LinearIsometry.toContinuousLinearMap <| LinearMap.isometryOfInner
    { toFun ψ := ⟨fun S => jordanWignerSign i S * ψ (S ∆ {i}), by
        refine (memℓp_gen_iff (by simp)).2 ?_
        simpa [norm_jordanWignerSign, Function.comp_def] using
          ((memℓp_gen_iff (by simp)).1 (lp.memℓp ψ)).comp_injective
            (symmDiff_left_injective ({i} : Finset ι))⟩
      map_add' ψ φ := by ext S; exact mul_add _ _ _
      map_smul' c ψ := by ext S; simp [mul_left_comm] }
    fun ψ φ => by
      rw [inner_eq_tsum_symmDiff i ψ φ, lp.inner_eq_tsum]
      refine tsum_congr fun S => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, lp.coe_mk, RCLike.inner_apply, map_mul,
        conj_jordanWignerSign]
      linear_combination
        (φ (S ∆ {i}) * starRingEnd ℂ (ψ (S ∆ {i}))) * jordanWignerSign_mul_self i S

lemma majoranaOperator_apply (i : ι) (ψ : FermionicFockSpace ι) (S : Finset ι) :
    majoranaOperator i ψ S = jordanWignerSign i S * ψ (S ∆ {i}) := rfl

/-- The Majorana operator `γ_i` of mode `i` fills that mode if it is empty and empties it if it is
occupied, up to the Jordan–Wigner sign: `γ_i |S⟩ = ± |S ∆ {i}⟩`. Here `|S⟩` is the state in which
exactly the modes in `S` are occupied. -/
lemma majoranaOperator_occupationState (i : ι) (S : Finset ι) :
    majoranaOperator i (occupationState S) = jordanWignerSign i S • occupationState (S ∆ {i}) := by
  ext T
  have h : T ∆ {i} = S ↔ T = S ∆ {i} := (symmDiff_left_involutive ({i} : Finset ι)).eq_iff
  by_cases hT : T = S ∆ {i}
  · simp [majoranaOperator_apply, occupationState_apply, hT, jordanWignerSign_symmDiff_of_le le_rfl]
  · simp [majoranaOperator_apply, occupationState_apply, h, hT]

/-!

## B. Self-adjointness and anticommutation relations

-/

/-- The Majorana operators are self-adjoint. -/
@[simp]
lemma star_majoranaOperator (i : ι) : star (majoranaOperator i) = majoranaOperator i := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ => ?_).symm
  rw [inner_eq_tsum_symmDiff i, lp.inner_eq_tsum]
  refine tsum_congr fun S => ?_
  simp [majoranaOperator_apply, jordanWignerSign_symmDiff_of_le le_rfl]
  ring

/-- The Majorana operator `γ_i` of mode `i` squares to one, `γ_i² = 1`: changing the occupation of a
mode twice gives back the original state. -/
lemma majoranaOperator_mul_self (i : ι) : majoranaOperator i * majoranaOperator i = 1 := by
  ext ψ S
  simp [majoranaOperator_apply, jordanWignerSign_symmDiff_of_le le_rfl, ← mul_assoc,
    jordanWignerSign_mul_self]

/-- The Majorana operators of two different modes anticommute. The sign comes from the later of the
two modes, whose Jordan–Wigner sign counts the occupation of the earlier one. -/
lemma majoranaOperator_anticommutation_of_lt {i j : ι} (h : i < j) :
    majoranaOperator i * majoranaOperator j + majoranaOperator j * majoranaOperator i = 0 := by
  ext ψ S
  simp [majoranaOperator_apply, jordanWignerSign_symmDiff_of_le h.le,
    jordanWignerSign_symmDiff_of_lt h, symmDiff_right_comm S {i} {j}]
  ring

/-- The canonical anticommutation relations `{γ_i, γ_j} = 2 δ_ij` of the Majorana operators
`γ_i` of the modes, as in Kitaev (2001), equation (2). -/
lemma majoranaOperator_anticommutation (i j : ι) :
    majoranaOperator i * majoranaOperator j + majoranaOperator j * majoranaOperator i =
      if i = j then 2 else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [majoranaOperator_anticommutation_of_lt h, ite_eq_right h.ne]
  · rw [majoranaOperator_mul_self, ite_eq_left rfl, one_add_one_eq_two]
  · rw [add_comm, majoranaOperator_anticommutation_of_lt h, ite_eq_right h.ne']

end QuantumMechanics.FermionicFockSpace
