/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.StabilizerGroup
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.SurfacePlaquette
/-!

# The planar surface code

## i. Overview

The planar surface code puts one qubit on every edge of a square patch of lattice with
`n + 1` qubits along each boundary, `(n + 1) ^ 2 + n ^ 2` qubits in all. Stars detect phase
flips and plaquettes detect bit flips. Unlike on the torus, the checks of each family are
independent, and the patch encodes one logical qubit.

The patch is turned through 90 degrees compared with Figure 7 of the reference. Strings of phase
flips connect the rough left and right boundaries. Strings of bit flips connect the smooth
bottom and top boundaries.

For `n = 0` there are no checks, and the code is a single unprotected qubit.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.surface` : the planar surface CSS code.
- `PauliGroup.CalderbankShorSteaneCode.syndrome_surface_eq_zero_iff` : local parity tests.
- `PauliGroup.CalderbankShorSteaneCode.syndrome_surfaceRowString` : a detected string end.
- `PauliGroup.CalderbankShorSteaneCode.finrank_codeSpace_surface` : one logical qubit.

## iii. Table of contents

- A. Code and local syndrome
- B. Syndrome of strings from the boundary
- C. Check ranks and code space dimension

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, Section III.A and Figure 7,
  pp. 24–27, <https://arxiv.org/pdf/1302.3428#page=24>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

/-!

## A. Code and local syndrome

-/

/-- The planar surface code with `n + 1` qubits along each boundary, rough on the left and
right and smooth at the top and bottom. For `n = 0` it has no checks. -/
def surface (n : ℕ) : CalderbankShorSteaneCode (SurfaceEdge n) :=
  ofChecks surfaceStar surfacePlaquette surfacePlaquette_dotProduct_surfaceStar

variable {n : ℕ}

lemma surface_xChecks :
    (surface n).xChecks = Submodule.span (ZMod 2) (Set.range surfaceStar) := rfl

lemma surfaceStar_mem_xChecks (v : Fin n × Fin (n + 1)) :
    surfaceStar v ∈ (surface n).xChecks :=
  mem_ofChecks_xChecks surfaceStar surfacePlaquette surfacePlaquette_dotProduct_surfaceStar v

/-- The star syndrome bit of the planar surface code counts the phase flips on the edges
meeting its vertex modulo two. -/
lemma syndrome_surfaceStar (e : PauliGroup (SurfaceEdge n))
    (x : Fin n) (y : Fin (n + 1)) :
    (surface n).stabilizerGroup.syndrome e
      ⟨_, (surface n).mem_stabilizerGroup_of_mem_xChecks (surfaceStar_mem_xChecks (x, y))⟩ =
      e.zPart (.horizontal x.castSucc y) + e.zPart (.horizontal x.succ y) +
        ∑ b : Fin n, ((if y = b.castSucc then 1 else 0) + (if y = b.succ then 1 else 0)) *
          e.zPart (.vertical x b) := by
  rw [syndrome_apply_of_mem_xChecks, surfaceStar_dotProduct]
  exact surfaceStar_mem_xChecks _

lemma surface_zChecks :
    (surface n).zChecks = Submodule.span (ZMod 2) (Set.range surfacePlaquette) := rfl

lemma surfacePlaquette_mem_zChecks (p : Fin (n + 1) × Fin n) :
    surfacePlaquette p ∈ (surface n).zChecks :=
  mem_ofChecks_zChecks surfaceStar surfacePlaquette surfacePlaquette_dotProduct_surfaceStar p

/-- The plaquette syndrome bit of the planar surface code counts the bit flips on the boundary
of its face modulo two. -/
lemma syndrome_surfacePlaquette (e : PauliGroup (SurfaceEdge n))
    (x : Fin (n + 1)) (y : Fin n) :
    (surface n).stabilizerGroup.syndrome e
      ⟨_, (surface n).mem_stabilizerGroup_of_mem_zChecks
        (surfacePlaquette_mem_zChecks (x, y))⟩ =
      e.xPart (.horizontal x y.castSucc) + e.xPart (.horizontal x y.succ) +
        ∑ a : Fin n, ((if x = a.castSucc then 1 else 0) + (if x = a.succ then 1 else 0)) *
          e.xPart (.vertical a y) := by
  rw [syndrome_apply_of_mem_zChecks, surfacePlaquette_dotProduct]
  exact surfacePlaquette_mem_zChecks _

/-- The planar surface code syndrome vanishes exactly for even bit-flip parity around every
face and even phase-flip parity at every vertex. -/
lemma syndrome_surface_eq_zero_iff
    (e : PauliGroup (SurfaceEdge n)) :
    (surface n).stabilizerGroup.syndrome e = 0 ↔
      (∀ p, surfacePlaquette p ⬝ᵥ e.xPart = 0) ∧
        (∀ v, surfaceStar v ⬝ᵥ e.zPart = 0) :=
  syndrome_ofChecks_eq_zero_iff surfaceStar surfacePlaquette
    surfacePlaquette_dotProduct_surfaceStar e

/-!

## B. Syndrome of strings from the boundary

-/

/-- A row string of phase flips on the planar surface code raises the syndrome bit of the star at
its end and of no other star, and of none once it reaches the right boundary. -/
lemma syndrome_surfaceRowString (row stop : Fin (n + 1)) (v : Fin n × Fin (n + 1)) :
    (surface n).stabilizerGroup.syndrome ⟨0, 0, surfaceRowString row stop⟩
      ⟨_, (surface n).mem_stabilizerGroup_of_mem_xChecks (surfaceStar_mem_xChecks v)⟩ =
      if v.1.castSucc = stop ∧ v.2 = row then 1 else 0 := by
  rw [syndrome_apply_of_mem_xChecks, surfaceStar_dotProduct_surfaceRowString]
  exact surfaceStar_mem_xChecks v

/-- A column string of bit flips on the planar surface code raises the syndrome bit of the
plaquette at its end and of no other plaquette, and of none once it reaches the top boundary. -/
lemma syndrome_surfaceColumnString (column stop : Fin (n + 1)) (p : Fin (n + 1) × Fin n) :
    (surface n).stabilizerGroup.syndrome ⟨0, surfaceColumnString column stop, 0⟩
      ⟨_, (surface n).mem_stabilizerGroup_of_mem_zChecks (surfacePlaquette_mem_zChecks p)⟩ =
      if p.2.castSucc = stop ∧ p.1 = column then 1 else 0 := by
  rw [syndrome_apply_of_mem_zChecks, surfacePlaquette_dotProduct_surfaceColumnString]
  exact surfacePlaquette_mem_zChecks p

/-- Phase flips on a full row of the planar surface code go undetected. -/
lemma syndrome_surfaceRowString_last (row : Fin (n + 1)) :
    (surface n).stabilizerGroup.syndrome ⟨0, 0, surfaceRowString row (Fin.last n)⟩ = 0 := by
  rw [syndrome_surface_eq_zero_iff]
  refine ⟨fun _ => dotProduct_zero _, fun v => ?_⟩
  simp [surfaceStar_dotProduct_surfaceRowString, (Fin.castSucc_lt_last v.1).ne]

/-- Bit flips on a full column of the planar surface code go undetected. -/
lemma syndrome_surfaceColumnString_last (column : Fin (n + 1)) :
    (surface n).stabilizerGroup.syndrome ⟨0, surfaceColumnString column (Fin.last n), 0⟩ = 0 := by
  rw [syndrome_surface_eq_zero_iff]
  refine ⟨fun p => ?_, fun _ => dotProduct_zero _⟩
  simp [surfacePlaquette_dotProduct_surfaceColumnString, (Fin.castSucc_lt_last p.2).ne]

/-!

## C. Check ranks and code space dimension

-/

variable (n)

/-- The planar surface code has one independent star check for every vertex. -/
lemma finrank_surface_xChecks : Module.finrank (ZMod 2) (surface n).xChecks = n * (n + 1) := by
  rw [surface_xChecks, finrank_span_eq_card (linearIndependent_surfaceStar n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The planar surface code has one independent plaquette check for every face. -/
lemma finrank_surface_zChecks : Module.finrank (ZMod 2) (surface n).zChecks = (n + 1) * n := by
  rw [surface_zChecks, finrank_span_eq_card (linearIndependent_surfacePlaquette n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The planar surface code encodes one logical qubit. -/
lemma finrank_codeSpace_surface :
    Module.finrank ℂ (surface n).stabilizerGroup.codeSpace = 2 := by
  rw [finrank_codeSpace, finrank_surface_xChecks, finrank_surface_zChecks, SurfaceEdge.card_eq]
  rw [show (n + 1) ^ 2 + n ^ 2 - (n * (n + 1) + (n + 1) * n) = 1 by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring]
  rfl

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
