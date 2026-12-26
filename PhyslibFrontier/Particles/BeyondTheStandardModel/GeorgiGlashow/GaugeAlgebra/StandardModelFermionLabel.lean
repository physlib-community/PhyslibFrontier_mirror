/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.FermionLabelEquiv
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.MultipletIndex
/-!

# The Georgi–Glashow labels of the Standard Model fermions

## i. Overview

`GeorgiGlashow.oneGenerationWithRightHandedNeutrino` lists the `16` fermions of one generation as
the `5̄`, the `10` and the singlet. `StandardModel.generationsWithRightHandedNeutrinos 1` lists
them as `Q`, `u^c`, `d^c`, `L`, `e^c` and `ν^c`. Here we give the Georgi–Glashow label of each
fermion in the Standard Model order.

The first three indices of the `5` are colors and the last two are weak indices. The fermion of
`Q` with color `c` and weak index `k` is the pair `(c, 3 + k)` of the `10`. The fermion of `u^c`
with color `c` is the pair of the two other colors, and `e^c` is the pair of the two weak indices.
The fermion of `d^c` with color `c` is the index `c` of the `5̄`. The fermion of `L` with weak
index `k` is the index `3 + (1 - k)` of the `5̄`. The singlet is `ν^c`.

Each label is that of exactly one fermion, so the labels give the Standard Model order of the
fermions of the Georgi–Glashow model.

## ii. Key results

- `GeorgiGlashow.standardModelFermionLabel` : the label of each fermion in the Standard Model
  order.
- `GeorgiGlashow.bijective_standardModelFermionLabel` : each label is that of exactly one fermion.
- `GeorgiGlashow.standardModelFermionLabel_quarkDoubletIndex` : the labels of the quark doublet. A
  similar lemma gives the labels of each of the other multiplets.

## iii. Table of contents

- A. The labels in the Standard Model order

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (how the
  Standard Model fermions fit in the `5̄` and the `10`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]

-/

@[expose] public section

namespace GeorgiGlashow

/-!

## A. The labels in the Standard Model order

-/

/-- The label in the Georgi–Glashow model of each of the `16` fermions of one generation, in the
  Standard Model order `Q`, `u^c`, `d^c`, `L`, `e^c`, `ν^c`. -/
def standardModelFermionLabel : Fin 16 → (Fin 5 ⊕ {p : Fin 5 × Fin 5 // p.1 < p.2}) ⊕ Fin 1 :=
  ![.inl (.inr ⟨(0, 3), by decide⟩), .inl (.inr ⟨(0, 4), by decide⟩),
    .inl (.inr ⟨(1, 3), by decide⟩), .inl (.inr ⟨(1, 4), by decide⟩),
    .inl (.inr ⟨(2, 3), by decide⟩), .inl (.inr ⟨(2, 4), by decide⟩),
    .inl (.inr ⟨(1, 2), by decide⟩), .inl (.inr ⟨(0, 2), by decide⟩),
    .inl (.inr ⟨(0, 1), by decide⟩),
    .inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inl 4), .inl (.inl 3),
    .inl (.inr ⟨(3, 4), by decide⟩), .inr 0]

/-- Each Georgi–Glashow label is that of exactly one Standard Model fermion. -/
lemma bijective_standardModelFermionLabel : Function.Bijective standardModelFermionLabel := by
  decide

/-- The fermion of `Q` with color `c` and weak index `k` is the pair `(c, 3 + k)` of the `10`. -/
lemma standardModelFermionLabel_quarkDoubletIndex (c : Fin 3) (k : Fin 2) :
    standardModelFermionLabel (StandardModel.quarkDoubletIndex c k) =
      .inl (.inr ⟨(Fin.castAdd 2 c, Fin.natAdd 3 k), by simp [Fin.lt_def]; omega⟩) := by
  revert c k
  decide

/-- The fermion of `u^c` with color `c` is the pair of the two other colors in the `10`. -/
lemma standardModelFermionLabel_upAntiquarkIndex (c : Fin 3) :
    standardModelFermionLabel (StandardModel.upAntiquarkIndex c) =
      .inl (.inr (![⟨(Fin.castAdd 2 1, Fin.castAdd 2 2), by decide⟩,
        ⟨(Fin.castAdd 2 0, Fin.castAdd 2 2), by decide⟩,
        ⟨(Fin.castAdd 2 0, Fin.castAdd 2 1), by decide⟩] c)) := by
  revert c
  decide

/-- The fermion of `d^c` with color `c` is the index `c` of the `5̄`. -/
lemma standardModelFermionLabel_downAntiquarkIndex (c : Fin 3) :
    standardModelFermionLabel (StandardModel.downAntiquarkIndex c) =
      .inl (.inl (Fin.castAdd 2 c)) := by
  revert c
  decide

/-- The fermion of `L` with weak index `k` is the index `3 + (1 - k)` of the `5̄`. -/
lemma standardModelFermionLabel_leptonDoubletIndex (k : Fin 2) :
    standardModelFermionLabel (StandardModel.leptonDoubletIndex k) =
      .inl (.inl (Fin.natAdd 3 (1 - k))) := by
  revert k
  decide

/-- The positron `e^c` is the pair of the two weak indices in the `10`. -/
lemma standardModelFermionLabel_positronIndex :
    standardModelFermionLabel StandardModel.positronIndex =
      .inl (.inr ⟨(Fin.natAdd 3 (0 : Fin 2), Fin.natAdd 3 (1 : Fin 2)), by decide⟩) := rfl

/-- The right-handed neutrino `ν^c` is the singlet. -/
lemma standardModelFermionLabel_rightHandedNeutrinoIndex :
    standardModelFermionLabel StandardModel.rightHandedNeutrinoIndex = .inr 0 := rfl

end GeorgiGlashow
