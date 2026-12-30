/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.StabilizerGroup
public import PhyslibFrontier.QuantumMechanics.PauliGroup.StabilizerGroup.TrivialLogicalPaulis.IsNontrivialLogicalPauli.CodeDistance
/-!

# Distance of a Calderbank–Shor–Steane code

## i. Overview

A mixed logical error can overlap its bit and phase flips on the same qubit. Removing either
kind of flip cannot increase its weight. For a CSS code the two kinds pass independent syndrome
tests, and at least one must remain nontrivial if the original error was nontrivial.
Thus it suffices to search binary strings rather than pairs of strings. A string must pass
all checks of the opposite type and lie outside the span of checks of its own type.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.le_codeDistance_iff` : lower bounds by pure errors.
- `PauliGroup.CalderbankShorSteaneCode.codeDistance_eq_iff` : a minimum binary weight certificate.
- `PauliGroup.CalderbankShorSteaneCode.codeDistance_ofChecks_eq_iff` : a certificate using rows.

## iii. Table of contents

- A. Distance certificates
- B. Tests on check rows

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section II.B,
  <https://arxiv.org/pdf/1302.3428#page=11>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

variable {ι : Type*} [Fintype ι] (C : CalderbankShorSteaneCode ι)

/-!

## A. Distance certificates

-/

/-- A lower bound on CSS distance holds exactly when it holds for every nontrivial pure
logical error. -/
lemma le_codeDistance_iff (d : ℕ∞) :
    d ≤ C.stabilizerGroup.codeDistance ↔ ∀ v : ι → ZMod 2,
      (C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, v, 0⟩ ∨
        C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, 0, v⟩) → d ≤ hammingNorm v := by
  rw [StabilizerGroup.le_codeDistance_iff]
  constructor
  · rintro h v (hx | hz)
    · have hv := h _ hx
      rw [weight_eq_hammingNorm_xPart_of_zPart_eq_zero rfl] at hv
      exact hv
    · have hv := h _ hz
      rw [weight_eq_hammingNorm_zPart_of_xPart_eq_zero rfl] at hv
      exact hv
  · intro h e he
    rcases C.isNontrivialLogicalPauli_xPart_or_zPart he with hx | hz
    · exact (h _ (.inl hx)).trans (by exact_mod_cast e.hammingNorm_xPart_le_weight)
    · exact (h _ (.inr hz)).trans (by exact_mod_cast e.hammingNorm_zPart_le_weight)

/-- CSS distance is the minimum Hamming weight outside one check space and orthogonal to
the other, with infinity for an empty search. -/
lemma codeDistance_eq_iInf :
    C.stabilizerGroup.codeDistance = ⨅ v : ι → ZMod 2,
      ⨅ _ : ((∀ z ∈ C.zChecks, z ⬝ᵥ v = 0) ∧ v ∉ C.xChecks) ∨
        ((∀ x ∈ C.xChecks, x ⬝ᵥ v = 0) ∧ v ∉ C.zChecks), (hammingNorm v : ℕ∞) := by
  apply eq_of_forall_le_iff
  intro d
  simp only [C.le_codeDistance_iff, le_iInf_iff]
  apply forall_congr'
  intro v
  rw [C.isNontrivialLogicalPauli_iff_of_zPart_eq_zero rfl,
    C.isNontrivialLogicalPauli_iff_of_xPart_eq_zero rfl]

/-- A finite CSS distance is attained by a pure bit or phase flip. -/
lemma exists_hammingNorm_eq_codeDistance (hd : C.stabilizerGroup.codeDistance ≠ ⊤) :
    ∃ v : ι → ZMod 2, (C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, v, 0⟩ ∨
      C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, 0, v⟩) ∧
      (hammingNorm v : ℕ∞) = C.stabilizerGroup.codeDistance := by
  rw [Ne, StabilizerGroup.codeDistance_eq_top_iff, not_not] at hd
  obtain ⟨e, he, hw⟩ := C.stabilizerGroup.exists_weight_eq_codeDistance hd
  have lower := (C.le_codeDistance_iff _).mp le_rfl
  rcases C.isNontrivialLogicalPauli_xPart_or_zPart he with hx | hz
  · refine ⟨_, .inl hx, le_antisymm ?_ (lower _ (.inl hx))⟩
    rw [← hw]
    exact_mod_cast e.hammingNorm_xPart_le_weight
  · refine ⟨_, .inr hz, le_antisymm ?_ (lower _ (.inr hz))⟩
    rw [← hw]
    exact_mod_cast e.hammingNorm_zPart_le_weight

/-- The finite CSS distance is the least weight attained by a nontrivial pure logical error. -/
lemma codeDistance_eq_iff (d : ℕ) :
    C.stabilizerGroup.codeDistance = d ↔
      (∃ v : ι → ZMod 2, (C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, v, 0⟩ ∨
        C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, 0, v⟩) ∧ hammingNorm v = d) ∧
      ∀ v : ι → ZMod 2, (C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, v, 0⟩ ∨
        C.stabilizerGroup.IsNontrivialLogicalPauli ⟨0, 0, v⟩) → d ≤ hammingNorm v := by
  constructor
  · intro hd
    obtain ⟨v, hv, hw⟩ := C.exists_hammingNorm_eq_codeDistance (by simp [hd])
    rw [hd] at hw
    refine ⟨⟨v, hv, by exact_mod_cast hw⟩, fun w h => ?_⟩
    have hl := (C.le_codeDistance_iff _).mp hd.ge w h
    exact_mod_cast hl
  · rintro ⟨⟨v, hv, rfl⟩, hl⟩
    refine le_antisymm ((C.le_codeDistance_iff _).mp le_rfl v hv) ?_
    exact (C.le_codeDistance_iff _).mpr fun w h => by exact_mod_cast hl w h

/-!

## B. Tests on check rows

-/

variable {κ ν : Type*} (X : κ → ι → ZMod 2) (Z : ν → ι → ZMod 2)
  (h : ∀ j k, Z j ⬝ᵥ X k = 0)

/-- A CSS distance lower bound can be checked on binary patterns using the supplied rows,
even when the rows are dependent. -/
lemma le_codeDistance_ofChecks_iff (d : ℕ∞) :
    d ≤ (ofChecks X Z h).stabilizerGroup.codeDistance ↔ ∀ v : ι → ZMod 2,
      (((∀ j, Z j ⬝ᵥ v = 0) ∧ v ∉ Submodule.span (ZMod 2) (Set.range X)) ∨
        ((∀ k, X k ⬝ᵥ v = 0) ∧ v ∉ Submodule.span (ZMod 2) (Set.range Z))) →
        d ≤ hammingNorm v := by
  simp [le_codeDistance_iff, isNontrivialLogicalPauli_ofChecks_iff]

/-- A CSS distance certificate needs only the parity checks and their row spans. -/
lemma codeDistance_ofChecks_eq_iff (d : ℕ) :
    (ofChecks X Z h).stabilizerGroup.codeDistance = d ↔
      (∃ v : ι → ZMod 2,
        (((∀ j, Z j ⬝ᵥ v = 0) ∧ v ∉ Submodule.span (ZMod 2) (Set.range X)) ∨
          ((∀ k, X k ⬝ᵥ v = 0) ∧ v ∉ Submodule.span (ZMod 2) (Set.range Z))) ∧
        hammingNorm v = d) ∧
      ∀ v : ι → ZMod 2,
        (((∀ j, Z j ⬝ᵥ v = 0) ∧ v ∉ Submodule.span (ZMod 2) (Set.range X)) ∨
          ((∀ k, X k ⬝ᵥ v = 0) ∧ v ∉ Submodule.span (ZMod 2) (Set.range Z))) →
        d ≤ hammingNorm v := by
  simp [codeDistance_eq_iff, isNontrivialLogicalPauli_ofChecks_iff]

/-- With identical X and Z checks, the CSS distance is the least weight of a binary word
that passes all checks and lies outside the row span. -/
lemma codeDistance_ofChecks_self_eq_iff (h : ∀ j k, X j ⬝ᵥ X k = 0) (d : ℕ) :
    (ofChecks X X h).stabilizerGroup.codeDistance = d ↔
      (∃ v : ι → ZMod 2, (∀ k, X k ⬝ᵥ v = 0) ∧
        v ∉ Submodule.span (ZMod 2) (Set.range X) ∧ hammingNorm v = d) ∧
      ∀ v : ι → ZMod 2, (∀ k, X k ⬝ᵥ v = 0) →
        v ∉ Submodule.span (ZMod 2) (Set.range X) → d ≤ hammingNorm v := by
  simp only [codeDistance_ofChecks_eq_iff, or_self, and_assoc, and_imp]

/-- For identical X and Z checks, a minimum nonzero word passing all checks certifies the
CSS distance if it lies outside the row span. -/
lemma codeDistance_ofChecks_self_eq_of_minimal (h : ∀ j k, X j ⬝ᵥ X k = 0)
    (v : ι → ZMod 2) (hv : ∀ k, X k ⬝ᵥ v = 0)
    (hout : v ∉ Submodule.span (ZMod 2) (Set.range X))
    (hmin : ∀ w : ι → ZMod 2, (∀ k, X k ⬝ᵥ w = 0) → w ≠ 0 →
      hammingNorm v ≤ hammingNorm w) :
    (ofChecks X X h).stabilizerGroup.codeDistance = hammingNorm v := by
  refine (codeDistance_ofChecks_self_eq_iff X h _).mpr ⟨⟨v, hv, hout, rfl⟩, ?_⟩
  intro w hw hwout
  exact hmin w hw fun he => hwout (he.symm ▸ Submodule.zero_mem _)

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
