/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.Basic
/-!

# Boxes in the hypercubic lattice

## i. Overview

A box is the finite set of sites whose integer coordinates all have absolute value at most a
given half-width. In two dimensions it is a square. The region outside a square is connected, so a
quantity which does not change there and vanishes far away is zero everywhere outside.

## ii. Key results

- `Crystal.hypercubicBox` : the sites with all coordinates bounded by a half-width.
- `Crystal.exists_subset_hypercubicBox` : every finite set of sites lies in a box.
- `Crystal.eq_zero_of_notMem_hypercubicBox` : vanishing outside a square.

## iii. Table of contents

- A. The box
- B. The outside of a square

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

variable {d L : ℕ}

/-! ## A. The box -/

/-- The sites whose coordinates all have absolute value at most the half-width `L`. -/
def hypercubicBox (d L : ℕ) : Finset (bravais d).Site :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(L : ℤ)) L).map
    ⟨fun n => ⟨n, default⟩, fun _ _ h => congrArg Site.cell h⟩

/-- A site lies in a box exactly when each of its coordinates is within the half-width. -/
lemma mem_hypercubicBox {x : (bravais d).Site} :
    x ∈ hypercubicBox d L ↔ ∀ j, (x.cell j).natAbs ≤ L := by
  simp only [hypercubicBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨n, hn, rfl⟩ j
    have := hn j
    exact (by omega : (n j).natAbs ≤ L)
  · intro h
    refine ⟨x.cell, fun j => ?_, bravais_site_ext_iff.2 rfl⟩
    have := h j
    omega

/-- Every finite set of sites lies in a box. -/
lemma exists_subset_hypercubicBox (s : Finset (bravais d).Site) : ∃ L, s ⊆ hypercubicBox d L :=
  ⟨s.sup fun x => Finset.univ.sup fun j => (x.cell j).natAbs, fun x hx =>
    mem_hypercubicBox.2 fun j =>
      (Finset.le_sup (f := fun j => (x.cell j).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun x => Finset.univ.sup fun j => (x.cell j).natAbs) hx)⟩

/-! ## B. The outside of a square -/

/-- A quantity on the square lattice vanishes outside a square if it vanishes on rays along the
first axis that miss the square and is unchanged by steps along the second axis outside it. -/
lemma eq_zero_of_notMem_hypercubicBox {α : Type*} [Zero α] {f : (bravais 2).Site → α}
    (hray : ∀ z, (∀ k : ℕ, k • (Pi.single 0 1 : Fin 2 → ℤ) +ᵥ z ∉ hypercubicBox 2 L) → f z = 0)
    (hstep : ∀ z, z ∉ hypercubicBox 2 L →
      (Pi.single 1 1 : Fin 2 → ℤ) +ᵥ z ∉ hypercubicBox 2 L →
      f ((Pi.single 1 1 : Fin 2 → ℤ) +ᵥ z) = f z)
    {y : (bravais 2).Site} (hy : y ∉ hypercubicBox 2 L) : f y = 0 := by
  by_cases h₁ : (y.cell 1).natAbs ≤ L
  swap
  · refine hray y fun k h => h₁ ?_
    simpa using mem_hypercubicBox.1 h 1
  by_cases h₀ : -(L : ℤ) ≤ y.cell 0
  · refine hray y fun k h => hy (mem_hypercubicBox.2 fun j => ?_)
    have h0 := mem_hypercubicBox.1 h 0
    fin_cases j
    · simp at h0 ⊢
      omega
    · exact h₁
  have hleft (m : ℕ) : m • (Pi.single 1 1 : Fin 2 → ℤ) +ᵥ y ∉ hypercubicBox 2 L := fun h => by
    have := mem_hypercubicBox.1 h 0
    simp at this
    omega
  have hconst (m : ℕ) : f (m • (Pi.single 1 1 : Fin 2 → ℤ) +ᵥ y) = f y := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hnext := hleft (m + 1)
      rw [succ_nsmul', add_vadd] at hnext ⊢
      rw [hstep _ (hleft m) hnext, ih]
  rw [← hconst (2 * L + 1)]
  refine hray _ fun k h => ?_
  have := mem_hypercubicBox.1 h 1
  simp at this
  omega

end Physlib.CondensedMatter.Crystal
