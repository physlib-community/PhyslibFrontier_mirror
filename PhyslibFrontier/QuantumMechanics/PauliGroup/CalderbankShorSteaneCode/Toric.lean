/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.StabilizerGroup
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.ToricPlaquette
/-!

# The square toric code

## i. Overview

The toric code puts one qubit on every edge of a periodic square lattice.
Stars detect phase flips and plaquettes detect bit flips. Each family has one
independent relation, leaving two logical qubits for any positive side length.
At side length one both checks vanish and the two qubits are unprotected.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.toric` : the periodic square CSS code.
- `PauliGroup.CalderbankShorSteaneCode.syndrome_toric_eq_zero_iff` : local parity tests.
- `PauliGroup.CalderbankShorSteaneCode.finrank_codeSpace_toric` : two logical qubits.

## iii. Table of contents

- A. Code and local syndrome
- B. Check ranks and code space dimension

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, pp. 25–26,
  <https://arxiv.org/pdf/1302.3428#page=25>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

/-!

## A. Code and local syndrome

-/

/-- The toric code on a periodic square lattice of side length `n` with horizontal
edges labelled by `false` and vertical edges by `true` at their starting vertices. -/
def toric (n : ℕ) [NeZero n] : CalderbankShorSteaneCode (Bool × ZMod n × ZMod n) :=
  ofChecks toricStar toricPlaquette toricPlaquette_dotProduct_toricStar

variable {n : ℕ} [NeZero n]

lemma toric_xChecks : (toric n).xChecks = Submodule.span (ZMod 2) (Set.range toricStar) := rfl

lemma toricStar_mem_xChecks (p : ZMod n × ZMod n) : toricStar p ∈ (toric n).xChecks :=
  mem_ofChecks_xChecks toricStar toricPlaquette toricPlaquette_dotProduct_toricStar p

/-- The star syndrome bit counts incident phase flips modulo two. -/
lemma syndrome_toricStar (e : PauliGroup (Bool × ZMod n × ZMod n)) (x y : ZMod n) :
    (toric n).stabilizerGroup.syndrome e
      ⟨_, (toric n).mem_stabilizerGroup_of_mem_xChecks (toricStar_mem_xChecks (x, y))⟩ =
      e.zPart (false, x, y) + e.zPart (false, x - 1, y) +
        (e.zPart (true, x, y) + e.zPart (true, x, y - 1)) := by
  rw [syndrome_apply_of_mem_xChecks, toricStar_dotProduct]
  exact toricStar_mem_xChecks _

lemma toric_zChecks : (toric n).zChecks = Submodule.span (ZMod 2) (Set.range toricPlaquette) := rfl

lemma toricPlaquette_mem_zChecks (p : ZMod n × ZMod n) : toricPlaquette p ∈ (toric n).zChecks :=
  mem_ofChecks_zChecks toricStar toricPlaquette toricPlaquette_dotProduct_toricStar p

/-- The plaquette syndrome bit counts boundary bit flips modulo two. -/
lemma syndrome_toricPlaquette (e : PauliGroup (Bool × ZMod n × ZMod n)) (x y : ZMod n) :
    (toric n).stabilizerGroup.syndrome e
      ⟨_, (toric n).mem_stabilizerGroup_of_mem_zChecks (toricPlaquette_mem_zChecks (x, y))⟩ =
      e.xPart (false, x, y) + e.xPart (false, x, y + 1) +
        (e.xPart (true, x, y) + e.xPart (true, x + 1, y)) := by
  rw [syndrome_apply_of_mem_zChecks, toricPlaquette_dotProduct]
  exact toricPlaquette_mem_zChecks _

/-- The toric syndrome vanishes exactly for even bit-flip parity around every face
and even phase-flip parity at every vertex. -/
lemma syndrome_toric_eq_zero_iff (e : PauliGroup (Bool × ZMod n × ZMod n)) :
    (toric n).stabilizerGroup.syndrome e = 0 ↔
      (∀ p, toricPlaquette p ⬝ᵥ e.xPart = 0) ∧ (∀ v, toricStar v ⬝ᵥ e.zPart = 0) :=
  syndrome_ofChecks_eq_zero_iff toricStar toricPlaquette toricPlaquette_dotProduct_toricStar e

/-!

## B. Check ranks and code space dimension

-/

variable (n)

/-- The number of independent star checks is one less than the number of vertices. -/
lemma finrank_toric_xChecks : Module.finrank (ZMod 2) (toric n).xChecks = n * n - 1 := by
  have h := (Fintype.linearCombination (ZMod 2)
    (toricStar (n := n))).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, ker_linearCombination_toricStar,
    finrank_span_singleton (by exact one_ne_zero), Module.finrank_pi, Fintype.card_prod,
    ZMod.card] at h
  rw [toric_xChecks, ← h, Nat.add_sub_cancel]

/-- The number of independent plaquette checks is one less than the number of faces. -/
lemma finrank_toric_zChecks : Module.finrank (ZMod 2) (toric n).zChecks = n * n - 1 := by
  have h := (Fintype.linearCombination (ZMod 2)
    (toricPlaquette (n := n))).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, ker_linearCombination_toricPlaquette,
    finrank_span_singleton (by exact one_ne_zero), Module.finrank_pi, Fintype.card_prod,
    ZMod.card] at h
  rw [toric_zChecks, ← h, Nat.add_sub_cancel]

/-- The toric code encodes two logical qubits. -/
lemma finrank_codeSpace_toric : Module.finrank ℂ (toric n).stabilizerGroup.codeSpace = 4 := by
  rw [finrank_codeSpace, finrank_toric_xChecks, finrank_toric_zChecks, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_prod, ZMod.card]
  have hn : 0 < n * n := Nat.mul_pos (NeZero.pos n) (NeZero.pos n)
  rw [show 2 * (n * n) - (n * n - 1 + (n * n - 1)) = 2 by omega]
  decide

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
