/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.OneGeneration
/-!

# The multiplet indices of one generation of Standard Model fermions

## i. Overview

One generation of Standard Model fermions with a right-handed neutrino has `16` left-handed Weyl
fermions. They form six multiplets: the quark doublet `Q`, the antiquarks `u^c` and `d^c`, the
lepton doublet `L`, the positron `e^c` and the right-handed neutrino `ν^c`. The fermions are
numbered in this order, as in `StandardModel.generationsWithRightHandedNeutrinos 1`.

Here we name the index of each fermion by its multiplet, its color and its weak index. The six
multiplets all have different hypercharges, so the hypercharge of a fermion tells its multiplet.

## ii. Key results

- `StandardModel.quarkDoubletIndex` : the index of a fermion of the quark doublet `Q`, given its
  color and its weak index. The indices of the other multiplets are defined in the same way.
- `StandardModel.eq_index_pair_or_hypercharge_ne` : two fermions of one generation are in the
  same multiplet or have different hypercharges.

## iii. Table of contents

- A. The index of each fermion
- B. The multiplets have different hypercharges

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4, Table 1 (the
  multiplets of one generation and their hypercharges),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]

-/

@[expose] public section

namespace StandardModel

/-!

## A. The index of each fermion

-/

/-- The index of the quark doublet `Q` with color `c` and weak index `k`. -/
abbrev quarkDoubletIndex (c : Fin 3) (k : Fin 2) : Fin 16 :=
  Fin.castAdd 1 (Fin.castAdd (3 * 1 + (3 * 1 + (1 * 2 + 1))) (finProdFinEquiv (c, k)))

/-- The index of the up antiquark `u^c` with color `c`. -/
abbrev upAntiquarkIndex (c : Fin 3) : Fin 16 :=
  Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.castAdd (3 * 1 + (1 * 2 + 1))
    (finProdFinEquiv (c, (0 : Fin 1)))))

/-- The index of the down antiquark `d^c` with color `c`. -/
abbrev downAntiquarkIndex (c : Fin 3) : Fin 16 :=
  Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.castAdd (1 * 2 + 1)
    (finProdFinEquiv (c, (0 : Fin 1))))))

/-- The index of the lepton doublet `L` with weak index `k`. -/
abbrev leptonDoubletIndex (k : Fin 2) : Fin 16 :=
  Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.natAdd (3 * 1) (Fin.castAdd 1
    (finProdFinEquiv ((0 : Fin 1), k))))))

/-- The index of the positron `e^c`. -/
abbrev positronIndex : Fin 16 :=
  Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.natAdd (3 * 1)
    (Fin.natAdd (1 * 2) (0 : Fin 1)))))

/-- The index of the right-handed neutrino `ν^c`, the last fermion. -/
abbrev rightHandedNeutrinoIndex : Fin 16 := Fin.natAdd 15 (0 : Fin 1)

/-!

## B. The multiplets have different hypercharges

-/

/-- Two fermions of one generation with a right-handed neutrino are in the same multiplet or have
  different hypercharges. -/
lemma eq_index_pair_or_hypercharge_ne (i j : Fin 16) :
    (∃ c k d l, i = quarkDoubletIndex c k ∧ j = quarkDoubletIndex d l) ∨
    (∃ c d, i = upAntiquarkIndex c ∧ j = upAntiquarkIndex d) ∨
    (∃ c d, i = downAntiquarkIndex c ∧ j = downAntiquarkIndex d) ∨
    (∃ k l, i = leptonDoubletIndex k ∧ j = leptonDoubletIndex l) ∨
    (i = positronIndex ∧ j = positronIndex) ∨
    (i = rightHandedNeutrinoIndex ∧ j = rightHandedNeutrinoIndex) ∨
    Fin.append hypercharge (fun _ : Fin 1 => 0) i ≠
      Fin.append hypercharge (fun _ : Fin 1 => 0) j := by
  have h : ∀ i : Fin 16, (∃ c k, i = quarkDoubletIndex c k) ∨ (∃ c, i = upAntiquarkIndex c) ∨
      (∃ c, i = downAntiquarkIndex c) ∨ (∃ k, i = leptonDoubletIndex k) ∨ i = positronIndex ∨
      i = rightHandedNeutrinoIndex := by decide
  rcases h i with ⟨c, k, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl <;>
  rcases h j with ⟨d, l, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ | rfl | rfl <;>
  first
  | refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
    simp only [Fin.append_left, Fin.append_right, hypercharge_eq_append]
    norm_num; done
  | exact .inl ⟨_, _, _, _, rfl, rfl⟩
  | exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  | exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))
  | exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl⟩)))
  | exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))

end StandardModel
