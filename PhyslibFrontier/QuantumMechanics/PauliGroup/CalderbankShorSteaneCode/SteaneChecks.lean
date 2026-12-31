/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.CodeDistance
/-!

# Check patterns of the Steane code

## i. Overview

The seven columns of the Hamming parity check matrix are the seven nonzero three-bit
strings. The first three form the identity matrix. This lets us recover the first three
bits of an undetected flip pattern from the remaining four.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.steaneChecks` : the common X and Z check patterns.
- `PauliGroup.CalderbankShorSteaneCode.linearIndependent_steaneChecks` : check independence.
- `PauliGroup.CalderbankShorSteaneCode.three_le_hammingNorm_of_steaneChecks_dotProduct_eq_zero` :
  minimum weight
  bound for undetected flips.

## iii. Table of contents

- A. Check rows
- B. Undetected flips

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, p. 18,
  <https://arxiv.org/pdf/1302.3428#page=18>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

/-!

## A. Check rows

-/

/-- The binary patterns of the three X checks and the three Z checks of the Steane code. -/
def steaneChecks : Fin 3 → Fin 7 → ZMod 2 :=
  ![![1, 0, 0, 1, 1, 0, 1], ![0, 1, 0, 1, 0, 1, 1], ![0, 0, 1, 0, 1, 1, 1]]

/-- Every X check of the Steane code overlaps every Z check on an even number of qubits. -/
lemma steaneChecks_dotProduct_steaneChecks_eq_zero :
    ∀ i j, steaneChecks i ⬝ᵥ steaneChecks j = 0 := by
  decide

/-- The three Steane checks of each type are independent. -/
lemma linearIndependent_steaneChecks : LinearIndependent (ZMod 2) steaneChecks := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hi := congrFun ha i.castSucc.castSucc.castSucc.castSucc
  fin_cases i <;> simpa [Fin.sum_univ_succ, steaneChecks] using hi

lemma finrank_span_steaneChecks :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range steaneChecks)) = 3 := by
  rw [finrank_span_eq_card linearIndependent_steaneChecks, Fintype.card_fin]

/-!

## B. Undetected flips

-/

variable {v : Fin 7 → ZMod 2}

/-- In a flip pattern passing the Steane checks, the last four bits determine the first three. -/
lemma eq_of_steaneChecks_dotProduct_eq_zero (h : ∀ i, steaneChecks i ⬝ᵥ v = 0) :
    v = ![v 3 + v 4 + v 6, v 3 + v 5 + v 6, v 4 + v 5 + v 6, v 3, v 4, v 5, v 6] := by
  have aux : ∀ a b c d : ZMod 2, a + (b + (c + d)) = 0 → a = b + c + d := by decide
  funext i
  fin_cases i
  · apply aux
    simpa [dotProduct, Fin.sum_univ_succ, steaneChecks] using h 0
  · apply aux
    simpa [dotProduct, Fin.sum_univ_succ, steaneChecks] using h 1
  · apply aux
    simpa [dotProduct, Fin.sum_univ_succ, steaneChecks] using h 2
  all_goals rfl

/-- Any nonempty pattern of flips passing the Steane checks affects at least three qubits. -/
lemma three_le_hammingNorm_of_steaneChecks_dotProduct_eq_zero
    (h : ∀ i, steaneChecks i ⬝ᵥ v = 0) (hne : v ≠ 0) :
    3 ≤ hammingNorm v := by
  have bound : ∀ a b c d : ZMod 2,
      let w := ![a + b + d, a + c + d, b + c + d, a, b, c, d]
      w ≠ 0 → 3 ≤ hammingNorm w := by decide
  rw [eq_of_steaneChecks_dotProduct_eq_zero h] at hne ⊢
  exact bound _ _ _ _ hne

/-- Among patterns passing all Steane checks, exactly the even patterns are products of checks
of the same type. -/
lemma mem_span_steaneChecks_iff (h : ∀ i, steaneChecks i ⬝ᵥ v = 0) :
    v ∈ Submodule.span (ZMod 2) (Set.range steaneChecks) ↔ (1 : Fin 7 → ZMod 2) ⬝ᵥ v = 0 := by
  constructor
  · intro hv
    clear h
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (by decide : ∀ j, (1 : Fin 7 → ZMod 2) ⬝ᵥ steaneChecks j = 0) i
    | zero => simp
    | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, zero_add]
    | smul _ _ _ ha => rw [dotProduct_smul, ha, smul_zero]
  · intro he
    have expansion : v = v 0 • steaneChecks 0 + v 1 • steaneChecks 1 + v 2 • steaneChecks 2 := by
      have aux : ∀ a b c d : ZMod 2,
          let w := ![a + b + d, a + c + d, b + c + d, a, b, c, d]
          (1 : Fin 7 → ZMod 2) ⬝ᵥ w = 0 →
            w = w 0 • steaneChecks 0 + w 1 • steaneChecks 1 + w 2 • steaneChecks 2 := by decide
      rw [eq_of_steaneChecks_dotProduct_eq_zero h] at he ⊢
      exact aux _ _ _ _ he
    have hm (i : Fin 3) : steaneChecks i ∈ Submodule.span (ZMod 2) (Set.range steaneChecks) :=
      Submodule.subset_span (Set.mem_range_self i)
    rw [expansion]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
      (Submodule.smul_mem _ _ (hm 2))

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
