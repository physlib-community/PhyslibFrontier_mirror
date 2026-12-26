/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Basic
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.Basic
/-!

# Two-particle scattering with complex four-momenta

## i. Overview

Crossing symmetry relates the amplitudes of the processes `A + B → C + D`, `A + C̄ → B̄ + D` and
`A + D̄ → C + B̄`. For real four-momenta these amplitudes are functions on separate regions, since
an incoming particle has positive energy and an outgoing one has negative energy. A path from one
region to another leads through complex four-momenta. In this module we define the kinematics of a
two-particle process with complex four-momenta, in three dimensions of space.

As for real four-momenta, all four particles are counted as incoming and are labelled `0`, `1`, `2`
and `3`. The four four-momenta sum to zero. Crossing is a relabelling of the particles, so the
permutations of the labels act on the kinematics.

Every real kinematics is also a complex one. The kinematics obtained in this way are those in which
all four four-momenta are real. Relabelling the particles gives the same result before and after
passing to complex four-momenta.

## ii. Key results

- `ComplexTwoToTwoKinematics` : four complex four-momenta, counted as incoming, which sum to zero.
- `ComplexTwoToTwoKinematics.ofReal` : real kinematics regarded as complex ones.
- `ComplexTwoToTwoKinematics.mem_range_ofReal_iff` : the real points are the kinematics with four
  real four-momenta.
- `ComplexTwoToTwoKinematics.perm_smul_momentum_apply` : relabelling the particles by a permutation.

## iii. Table of contents

- A. The complex kinematics
- B. Conservation of four-momentum
- C. Real kinematics
- D. Relabelling the particles

## iv. References

* Mizera, Crossing symmetry in the planar limit, section IV.A.1, a path through complex
  four-momenta which sum to zero. It exchanges the signs of the energies of two particles.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]

-/

@[expose] public section

open Lorentz

/-!

## A. The complex kinematics

-/

/-- The complex four-momenta of the four particles in a two-particle scattering process. All four
are counted as incoming, and the particles are labelled `0`, `1`, `2` and `3`. -/
@[ext]
structure ComplexTwoToTwoKinematics where
  /-- The complex four-momentum of each of the four particles, counted as incoming. -/
  momentum : Fin 4 → ComplexVector
  /-- The four incoming four-momenta sum to zero, by conservation of four-momentum. -/
  sum_momentum : ∑ i, momentum i = 0

namespace ComplexTwoToTwoKinematics

variable (K : ComplexTwoToTwoKinematics)

/-!

## B. Conservation of four-momentum

-/

/-- By conservation of four-momentum, the total four-momentum of the particles `0` and `1` is
minus that of the particles `2` and `3`. -/
lemma momentum_zero_add_momentum_one :
    K.momentum 0 + K.momentum 1 = -(K.momentum 2 + K.momentum 3) :=
  eq_neg_of_add_eq_zero_left (by rw [← K.sum_momentum, Fin.sum_univ_four]; abel)

/-- By conservation of four-momentum, the total four-momentum of the particles `0` and `2` is
minus that of the particles `1` and `3`. -/
lemma momentum_zero_add_momentum_two :
    K.momentum 0 + K.momentum 2 = -(K.momentum 1 + K.momentum 3) :=
  eq_neg_of_add_eq_zero_left (by rw [← K.sum_momentum, Fin.sum_univ_four]; abel)

/-- By conservation of four-momentum, the total four-momentum of the particles `0` and `3` is
minus that of the particles `1` and `2`. -/
lemma momentum_zero_add_momentum_three :
    K.momentum 0 + K.momentum 3 = -(K.momentum 1 + K.momentum 2) :=
  eq_neg_of_add_eq_zero_left (by rw [← K.sum_momentum, Fin.sum_univ_four]; abel)

/-!

## C. Real kinematics

-/

/-- The kinematics of a process with real four-momenta, regarded as complex kinematics. -/
noncomputable def ofReal (K : TwoToTwoKinematics 3) : ComplexTwoToTwoKinematics where
  momentum i := ComplexVector.ofReal (K.momentum i)
  sum_momentum := by rw [← map_sum, K.sum_momentum, map_zero]

/-- The complex four-momentum of each particle in real kinematics is its real four-momentum. -/
@[simp]
lemma ofReal_momentum (K : TwoToTwoKinematics 3) (i : Fin 4) :
    (ofReal K).momentum i = ComplexVector.ofReal (K.momentum i) := rfl

/-- Two real kinematics are equal if they are equal as complex kinematics. -/
lemma ofReal_injective : Function.Injective ofReal := fun K K' h =>
  TwoToTwoKinematics.ext (funext fun i => ComplexVector.ofReal_injective (by
    rw [← ofReal_momentum, h, ofReal_momentum]))

/-- Complex kinematics come from real kinematics exactly when all four four-momenta are real. -/
lemma mem_range_ofReal_iff :
    K ∈ Set.range ofReal ↔ ∀ i, K.momentum i ∈ Set.range ComplexVector.ofReal := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨K, rfl⟩ i
    exact ⟨K.momentum i, rfl⟩
  · choose p hp using h
    refine ⟨⟨p, ComplexVector.ofReal_injective ?_⟩, ComplexTwoToTwoKinematics.ext (funext hp)⟩
    rw [map_sum, map_zero, ← K.sum_momentum]
    exact Finset.sum_congr rfl fun i _ => hp i

/-!

## D. Relabelling the particles

-/

/-- The permutations of the four labels act on the complex kinematics by relabelling the particles.
The particle with label `i` gets the label `σ i` under the permutation `σ`. -/
instance : MulAction (Equiv.Perm (Fin 4)) ComplexTwoToTwoKinematics where
  smul σ K := ⟨fun i => K.momentum (σ⁻¹ i), (Equiv.sum_comp σ⁻¹ K.momentum).trans K.sum_momentum⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- After relabelling by the permutation `σ`, the particle with label `i` has the four-momentum
that the particle with label `σ⁻¹ i` had before. -/
lemma perm_smul_momentum (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (σ • K).momentum i = K.momentum (σ⁻¹ i) := rfl

/-- Relabelling by the permutation `σ` gives the four-momentum of the particle `i` to the
particle `σ i`. -/
@[simp]
lemma perm_smul_momentum_apply (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (σ • K).momentum (σ i) = K.momentum i := by
  rw [perm_smul_momentum, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Relabelling the particles of real kinematics gives the same result before and after passing to
complex four-momenta. -/
lemma ofReal_perm_smul (σ : Equiv.Perm (Fin 4)) (K : TwoToTwoKinematics 3) :
    ofReal (σ • K) = σ • ofReal K := rfl

end ComplexTwoToTwoKinematics
