/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.Toric
public import PhyslibFrontier.QuantumMechanics.PauliGroup.CalderbankShorSteaneCode.CodeDistance
/-!

# Straight loops of the toric code

## i. Overview

A Z string follows a row or column of edges. An X string follows a dual lattice
line and acts on the edges it crosses. We index both strings by the direction
of the qubit edges, not by the direction of travel. Matching directions give
one crossing, independent of both offsets. The two directions therefore give
two pairs of logical Paulis, even on the one-site torus.

## ii. Key results

- `PauliGroup.CalderbankShorSteaneCode.toricLoop` : a binary pattern on a lattice line.
- `PauliGroup.CalderbankShorSteaneCode.toricLoop_dotProduct_toricLoop` : crossing parity.
- `PauliGroup.CalderbankShorSteaneCode.codeDistance_toric_le` : the side length bounds
  the distance from above.

## iii. Table of contents

- A. Edge patterns and intersections
- B. Local checks and logical operators
- C. Logical Pauli algebra and distance
- D. Translating loops

## iv. References

* B. M. Terhal, Quantum Error Correction for Quantum Memories, pp. 25–26,
  <https://arxiv.org/pdf/1302.3428#page=25>. [ref: terhal2015]

-/

@[expose] public section

namespace QuantumMechanics.PauliGroup.CalderbankShorSteaneCode

/-!

## A. Edge patterns and intersections

-/

variable {n : ℕ}

/-- A line of qubits on edges of direction `d` (`false` horizontal, `true` vertical).
The flag `a` selects the coordinate held fixed at `t` (`false` for x, `true` for y).
Taking `a = d` gives a dual X loop and taking the opposite flag gives a primal Z loop. -/
def toricLoop (d a : Bool) (t : ZMod n) (e : Bool × ZMod n × ZMod n) : ZMod 2 :=
  if e.1 = d ∧ (if a then e.2.2 else e.2.1) = t then 1 else 0

variable (d a : Bool) (t u : ZMod n)

lemma toricLoop_apply (b : Bool) (x y : ZMod n) :
    toricLoop d a t (b, x, y) = if b = d ∧ (if a then y else x) = t then 1 else 0 := rfl

variable [NeZero n]

/-- The parity of a pattern along a toric loop is the sum over the free coordinate. -/
lemma toricLoop_dotProduct (v : Bool × ZMod n × ZMod n → ZMod 2) :
    toricLoop d a t ⬝ᵥ v = ∑ i : ZMod n, v (d, if a then i else t, if a then t else i) := by
  cases d <;> cases a <;> simp [dotProduct, Fintype.sum_prod_type, toricLoop_apply, ite_mul]

/-- A dual loop and a primal loop intersect with odd parity exactly when they
act on the same edge direction. -/
lemma toricLoop_dotProduct_toricLoop :
    toricLoop d d t ⬝ᵥ toricLoop a (!a) u = if d = a then 1 else 0 := by
  rw [toricLoop_dotProduct]
  cases d <;> cases a <;> simp [toricLoop_apply]

/-- A straight toric loop contains one qubit per lattice spacing around the torus. -/
lemma hammingNorm_toricLoop : hammingNorm (toricLoop d a t) = n := by
  let f := fun i : ZMod n => (d, if a then i else t, if a then t else i)
  have hf : Function.Injective f := by
    intro i j h
    cases a <;> simpa [f] using h
  have hs : Finset.univ.filter (fun e => toricLoop d a t e ≠ 0) = Finset.univ.image f := by
    ext ⟨b, x, y⟩
    cases a <;> simp [toricLoop_apply, f, eq_comm]
  rw [hammingNorm, hs, Finset.card_image_of_injective _ hf, Finset.card_univ, ZMod.card]

/-- Odd overlap with every parallel translate of a toric loop requires at least
one occupied edge per lattice spacing. -/
lemma le_hammingNorm_of_toricLoop_dotProduct_ne_zero {d a : Bool}
    {v : Bool × ZMod n × ZMod n → ZMod 2} (h : ∀ t, toricLoop d a t ⬝ᵥ v ≠ 0) :
    n ≤ hammingNorm v := by
  let f := fun e : Bool × ZMod n × ZMod n => if a then e.2.2 else e.2.1
  let s := Finset.univ.filter fun e => v e ≠ 0
  have cover : Finset.univ ⊆ s.image f := by
    intro t _
    have ht := h t
    rw [toricLoop_dotProduct] at ht
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      by cases a <;> rfl⟩
  have bound := (Finset.card_le_card cover).trans Finset.card_image_le
  rwa [Finset.card_univ, ZMod.card] at bound

/-!

## B. Local checks and logical operators

-/

/-- A dual X loop triggers no plaquette check. -/
lemma toricPlaquette_dotProduct_toricLoop (p : ZMod n × ZMod n) :
    toricPlaquette p ⬝ᵥ toricLoop d d t = 0 := by
  obtain ⟨x, y⟩ := p
  rw [toricPlaquette_dotProduct]
  cases d <;> simp [toricLoop_apply, CharTwo.add_self_eq_zero]

/-- A primal Z loop triggers no star check. -/
lemma toricStar_dotProduct_toricLoop (p : ZMod n × ZMod n) :
    toricStar p ⬝ᵥ toricLoop d (!d) t = 0 := by
  obtain ⟨x, y⟩ := p
  rw [toricStar_dotProduct]
  cases d <;> simp [toricLoop_apply, CharTwo.add_self_eq_zero]

/-- A straight X loop has zero toric syndrome. -/
lemma syndrome_toricLoop_x :
    (toric n).stabilizerGroup.syndrome ⟨0, toricLoop d d t, 0⟩ = 0 := by
  rw [syndrome_toric_eq_zero_iff]
  exact ⟨toricPlaquette_dotProduct_toricLoop d t, fun _ => dotProduct_zero _⟩

/-- A straight Z loop has zero toric syndrome. -/
lemma syndrome_toricLoop_z :
    (toric n).stabilizerGroup.syndrome ⟨0, 0, toricLoop d (!d) t⟩ = 0 := by
  rw [syndrome_toric_eq_zero_iff]
  exact ⟨fun _ => dotProduct_zero _, toricStar_dotProduct_toricLoop d t⟩

/-- Every product of plaquette checks has even overlap with each dual loop. -/
lemma toricLoop_dotProduct_of_mem_zChecks {z : Bool × ZMod n × ZMod n → ZMod 2}
    (hz : z ∈ (toric n).zChecks) : toricLoop d d t ⬝ᵥ z = 0 := by
  rw [dotProduct_comm]
  exact (((toric n).syndrome_eq_zero_iff _).mp (syndrome_toricLoop_x d t)).1 z hz

/-- Every product of star checks has even overlap with each primal loop. -/
lemma toricLoop_dotProduct_of_mem_xChecks {x : Bool × ZMod n × ZMod n → ZMod 2}
    (hx : x ∈ (toric n).xChecks) : toricLoop d (!d) t ⬝ᵥ x = 0 := by
  rw [dotProduct_comm]
  exact (((toric n).syndrome_eq_zero_iff _).mp (syndrome_toricLoop_z d t)).2 x hx

/-- A straight dual loop winding once around the torus cannot be generated by stars. -/
lemma toricLoop_notMem_xChecks : toricLoop d d t ∉ (toric n).xChecks := by
  intro h
  have he := toricLoop_dotProduct_of_mem_xChecks d t h
  rw [dotProduct_comm, toricLoop_dotProduct_toricLoop, ite_eq_left rfl] at he
  exact one_ne_zero he

/-- A straight primal loop winding once around the torus cannot be generated by plaquettes. -/
lemma toricLoop_notMem_zChecks : toricLoop d (!d) t ∉ (toric n).zChecks := by
  intro h
  have he := toricLoop_dotProduct_of_mem_zChecks d t h
  rw [toricLoop_dotProduct_toricLoop, ite_eq_left rfl] at he
  exact one_ne_zero he

/-- A straight dual loop implements a nontrivial logical X. -/
lemma isNontrivialLogicalPauli_toricLoop_x :
    (toric n).stabilizerGroup.IsNontrivialLogicalPauli ⟨0, toricLoop d d t, 0⟩ := by
  rw [isNontrivialLogicalPauli_iff_of_zPart_eq_zero _ rfl]
  exact ⟨(((toric n).syndrome_eq_zero_iff _).mp (syndrome_toricLoop_x d t)).1,
    toricLoop_notMem_xChecks d t⟩

/-- A straight primal loop implements a nontrivial logical Z. -/
lemma isNontrivialLogicalPauli_toricLoop_z :
    (toric n).stabilizerGroup.IsNontrivialLogicalPauli ⟨0, 0, toricLoop d (!d) t⟩ := by
  rw [isNontrivialLogicalPauli_iff_of_xPart_eq_zero _ rfl]
  exact ⟨(((toric n).syndrome_eq_zero_iff _).mp (syndrome_toricLoop_z d t)).2,
    toricLoop_notMem_zChecks d t⟩

/-!

## C. Logical Pauli algebra and distance

-/

/-- Straight logical X and Z loops acting on the same edge direction anticommute. -/
lemma toricLoop_mul_eq_neg_mul :
    (⟨0, toricLoop d d t, 0⟩ : PauliGroup _) * ⟨0, 0, toricLoop d (!d) u⟩ =
      -(⟨0, 0, toricLoop d (!d) u⟩ * ⟨0, toricLoop d d t, 0⟩) := by
  simp [mul_eq_neg_mul_iff, toricLoop_dotProduct_toricLoop]

/-- Straight logical X and Z loops commute exactly for distinct edge directions. -/
lemma commute_toricLoop_x_toricLoop_z_iff :
    Commute (⟨0, toricLoop d d t, 0⟩ : PauliGroup _) ⟨0, 0, toricLoop a (!a) u⟩ ↔ d ≠ a := by
  simp [commute_iff, toricLoop_dotProduct_toricLoop]

/-- Any two straight logical X loops commute. -/
lemma commute_toricLoop_x_toricLoop_x :
    Commute (⟨0, toricLoop d d t, 0⟩ : PauliGroup _) ⟨0, toricLoop a a u, 0⟩ := by
  simp [commute_iff]

/-- Any two straight logical Z loops commute. -/
lemma commute_toricLoop_z_toricLoop_z :
    Commute (⟨0, 0, toricLoop d (!d) t⟩ : PauliGroup _) ⟨0, 0, toricLoop a (!a) u⟩ := by
  simp [commute_iff]

/-- A straight logical X loop on the square toric code has weight equal to the
lattice side length. -/
lemma weight_toricLoop_x : (⟨0, toricLoop d d t, 0⟩ : PauliGroup _).weight = n := by
  rw [weight_eq_hammingNorm_xPart_of_zPart_eq_zero rfl]
  exact hammingNorm_toricLoop d d t

/-- A straight logical Z loop on the square toric code has weight equal to the
lattice side length. -/
lemma weight_toricLoop_z : (⟨0, 0, toricLoop d (!d) t⟩ : PauliGroup _).weight = n := by
  rw [weight_eq_hammingNorm_zPart_of_xPart_eq_zero rfl]
  exact hammingNorm_toricLoop d (!d) t

/-- The toric code distance is at most the side length of the lattice. -/
lemma codeDistance_toric_le (n : ℕ) [NeZero n] :
    (toric n).stabilizerGroup.codeDistance ≤ n := by
  have h := (toric n).stabilizerGroup.codeDistance_le_weight
    (isNontrivialLogicalPauli_toricLoop_x false (0 : ZMod n))
  rwa [weight_toricLoop_x] at h

/-!

## D. Translating loops

-/

/-- Two adjacent dual loops differ by a strip of star checks. -/
lemma toricLoop_add_toricLoop_add_one_mem_xChecks :
    toricLoop d d t + toricLoop d d (t + 1) ∈ (toric n).xChecks := by
  rw [toric_xChecks, ← Fintype.range_linearCombination]
  refine ⟨fun p => if (if d then p.2 else p.1) = t + 1 then 1 else 0, ?_⟩
  funext ⟨e, x, y⟩
  cases d <;> cases e <;>
    simp [linearCombination_toricStar_horizontal, linearCombination_toricStar_vertical,
      toricLoop_apply, add_left_inj, CharTwo.add_self_eq_zero, add_comm]

private lemma toricLoop_add_toricLoop_mem_of_adjacent
    (S : Submodule (ZMod 2) (Bool × ZMod n × ZMod n → ZMod 2))
    (hs : ∀ v, toricLoop d a v + toricLoop d a (v + 1) ∈ S) :
    toricLoop d a t + toricLoop d a u ∈ S := by
  obtain ⟨i, hi⟩ := ZMod.natCast_zmod_surjective (u - t)
  rw [← sub_add_cancel u t, ← hi]
  clear hi
  have h : ∀ v : Bool × ZMod n × ZMod n → ZMod 2, v + v = 0 := by
    intro v
    funext e
    exact CharTwo.add_self_eq_zero (v e)
  induction i with
  | zero => simp [h]
  | succ i ih =>
    have hm := S.add_mem ih (hs ((i : ZMod n) + t))
    rw [add_assoc, ← add_assoc (toricLoop d a ((i : ZMod n) + t)), h, zero_add] at hm
    rwa [Nat.cast_succ, add_right_comm (i : ZMod n)]

/-- Parallel dual loops represent the same logical X at any offset. -/
lemma toricLoop_add_toricLoop_mem_xChecks :
    toricLoop d d t + toricLoop d d u ∈ (toric n).xChecks :=
  toricLoop_add_toricLoop_mem_of_adjacent d d t u _
    (fun v => toricLoop_add_toricLoop_add_one_mem_xChecks d v)

/-- Two adjacent primal loops differ by a strip of plaquette checks. -/
lemma toricLoop_add_toricLoop_add_one_mem_zChecks :
    toricLoop d (!d) t + toricLoop d (!d) (t + 1) ∈ (toric n).zChecks := by
  rw [toric_zChecks, ← Fintype.range_linearCombination]
  refine ⟨fun p => if (if (!d) then p.2 else p.1) = t then 1 else 0, ?_⟩
  funext ⟨e, x, y⟩
  cases d <;> cases e <;>
    simp [linearCombination_toricPlaquette_horizontal, linearCombination_toricPlaquette_vertical,
      toricLoop_apply, sub_eq_iff_eq_add, CharTwo.add_self_eq_zero]

/-- Parallel primal loops represent the same logical Z at any offset. -/
lemma toricLoop_add_toricLoop_mem_zChecks :
    toricLoop d (!d) t + toricLoop d (!d) u ∈ (toric n).zChecks :=
  toricLoop_add_toricLoop_mem_of_adjacent d (!d) t u _
    (fun v => toricLoop_add_toricLoop_add_one_mem_zChecks d v)

variable {p : PauliGroup (Bool × ZMod n × ZMod n)}

/-- For an undetected error, bit-flip parity along a primal loop is independent of offset. -/
lemma toricLoop_dotProduct_xPart_eq (hp : (toric n).stabilizerGroup.syndrome p = 0) (d : Bool) :
    toricLoop d (!d) t ⬝ᵥ p.xPart = toricLoop d (!d) u ⬝ᵥ p.xPart := by
  rw [← CharTwo.add_eq_zero, ← add_dotProduct]
  exact (((toric n).syndrome_eq_zero_iff p).mp hp).1 _ (toricLoop_add_toricLoop_mem_zChecks d t u)

/-- For an undetected error, phase-flip parity along a dual loop is independent of offset. -/
lemma toricLoop_dotProduct_zPart_eq (hp : (toric n).stabilizerGroup.syndrome p = 0) (d : Bool) :
    toricLoop d d t ⬝ᵥ p.zPart = toricLoop d d u ⬝ᵥ p.zPart := by
  rw [← CharTwo.add_eq_zero, ← add_dotProduct]
  exact (((toric n).syndrome_eq_zero_iff p).mp hp).2 _ (toricLoop_add_toricLoop_mem_xChecks d t u)

end QuantumMechanics.PauliGroup.CalderbankShorSteaneCode
