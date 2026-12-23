/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.OneGeneration
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# Generations of Standard Model fermions with right-handed neutrinos

## i. Overview

Neutrinos have small masses. A common way to explain them adds one right-handed neutrino to each
generation of Standard Model fermions. It is a Standard Model singlet: no gluon, weak boson or
hypercharge acts on it. We write it as a left-handed Weyl fermion, its charge conjugate `ν^c`.
One generation is then made of `16` fermions:
`(3, 2)_{1/6} ⊕ (3̄, 1)_{-2/3} ⊕ (3̄, 1)_{1/3} ⊕ (1, 2)_{-1/2} ⊕ (1, 1)_{1} ⊕ (1, 1)_{0}`.
Here `⊕` and `(color, weak)_hypercharge` are as in `StandardModel.oneGeneration`.

With `N` such generations, the Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` acts on
`16 N` left-handed Weyl fermions. For three generations, these are the `48` fermions on which
Allanach, Gripaios and Tooby-Smith classify the semisimple extensions of the Standard Model gauge
algebra. This action is their embedding `γ` of the Standard Model gauge algebra in `su(48)`.

The fermions are numbered generation by generation. Within each generation they are in the order
of `StandardModel.oneGeneration`, followed by the right-handed neutrino. Any other numbering
differs from this one by a permutation of the fermions.

When there is at least one generation (`N ≥ 1`), the action is faithful: different generators act
differently on the fermions. So it is an embedding, as the paper requires of `γ`. Each generation
contributes the cubic anomaly of `oneGeneration`, and the right-handed neutrinos contribute
nothing. So `N ≥ 1` generations are anomaly free exactly when `oneGeneration` is.

## ii. Key results

- `StandardModel.generationsWithRightHandedNeutrinos` : the Standard Model gauge algebra acting on
  `N` generations of fermions, each with a right-handed neutrino.
- `StandardModel.injective_toLieHom_generationsWithRightHandedNeutrinos` : when there is at
  least one generation (`N ≥ 1`), the action is faithful.
- `StandardModel.cubicAnomaly_generationsWithRightHandedNeutrinos` : the cubic anomaly of `N`
  generations is `N` times that of `oneGeneration`.
- `StandardModel.isAnomalyFree_generationsWithRightHandedNeutrinos_iff` : `N ≥ 1` generations are
  anomaly free exactly when `oneGeneration` is.

## iii. Table of contents

- A. Generations with right-handed neutrinos
- B. The action is faithful
- C. The cubic anomaly

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the matter is three generations of Standard Model fermions plus three Standard Model singlets,
  `48` Weyl fermions in all, https://arxiv.org/pdf/2104.14555v3#page=1
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace StandardModel

open FermionRepresentation

/-!

## A. Generations with right-handed neutrinos

The generations are added one at a time, each as the one generation `oneGeneration` together with
one gauge singlet, `trivial GaugeAlgebra 1`.

-/

/-- The Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` acting on `N` generations of fermions,
  each with a right-handed neutrino: `16 N` left-handed Weyl fermions. Each generation is
  `(3, 2)_{1/6} ⊕ (3̄, 1)_{-2/3} ⊕ (3̄, 1)_{1/3} ⊕ (1, 2)_{-1/2} ⊕ (1, 1)_{1} ⊕ (1, 1)_{0}`. The
  last fermion of each generation is the right-handed neutrino, a Standard Model singlet. -/
noncomputable def generationsWithRightHandedNeutrinos :
    (N : ℕ) → FermionRepresentation GaugeAlgebra (16 * N)
  | 0 => trivial GaugeAlgebra 0
  | N + 1 => (generationsWithRightHandedNeutrinos N).directSum
      (oneGeneration.directSum (trivial GaugeAlgebra 1))

/-- With no generations there are no fermions. -/
lemma generationsWithRightHandedNeutrinos_zero :
    generationsWithRightHandedNeutrinos 0 = trivial GaugeAlgebra 0 := rfl

/-- Adding a generation adds one generation of fermions and its right-handed neutrino after the
  fermions already there. -/
lemma generationsWithRightHandedNeutrinos_succ (N : ℕ) :
    generationsWithRightHandedNeutrinos (N + 1) = (generationsWithRightHandedNeutrinos N).directSum
      (oneGeneration.directSum (trivial GaugeAlgebra 1)) := rfl

/-!

## B. The action is faithful

The last generation alone already tells all generators apart, since the Standard Model gauge
algebra acts faithfully on one generation, `injective_toLieHom_oneGeneration`.

-/

/-- When there is at least one generation (`N ≥ 1`), the Standard Model gauge algebra acts
  faithfully on the fermions: different generators act differently. So this action embeds the
  Standard Model gauge algebra in `su(16 N)`. -/
lemma injective_toLieHom_generationsWithRightHandedNeutrinos {N : ℕ} (hN : N ≠ 0) :
    Function.Injective (generationsWithRightHandedNeutrinos N).toLieHom := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [generationsWithRightHandedNeutrinos_succ]
  exact injective_toLieHom_directSum_right _
    (injective_toLieHom_directSum_left _ injective_toLieHom_oneGeneration)

/-!

## C. The cubic anomaly

The right-handed neutrinos are gauge singlets, so they do not run in any triangle diagram. Each
generation then contributes the cubic anomaly of `oneGeneration`.

-/

/-- The cubic anomaly of `N` generations with right-handed neutrinos is `N` times the cubic
  anomaly of `oneGeneration`: each generation contributes the same, and the right-handed
  neutrinos contribute nothing. -/
lemma cubicAnomaly_generationsWithRightHandedNeutrinos (N : ℕ) (a b c : GaugeAlgebra) :
    (generationsWithRightHandedNeutrinos N).cubicAnomaly a b c =
      N * oneGeneration.cubicAnomaly a b c := by
  induction N with
  | zero => simp [generationsWithRightHandedNeutrinos_zero]
  | succ N ih =>
    rw [generationsWithRightHandedNeutrinos_succ, cubicAnomaly_directSum, cubicAnomaly_directSum,
      ih, cubicAnomaly_trivial]
    push_cast
    ring

/-- For `N ≥ 1`, `N` generations with right-handed neutrinos are anomaly free exactly when one
  generation without them, `oneGeneration`, is. -/
lemma isAnomalyFree_generationsWithRightHandedNeutrinos_iff {N : ℕ} (hN : N ≠ 0) :
    (generationsWithRightHandedNeutrinos N).IsAnomalyFree ↔ oneGeneration.IsAnomalyFree := by
  simp only [IsAnomalyFree, cubicAnomaly_generationsWithRightHandedNeutrinos, mul_eq_zero,
    Nat.cast_eq_zero, hN, false_or]

end StandardModel
