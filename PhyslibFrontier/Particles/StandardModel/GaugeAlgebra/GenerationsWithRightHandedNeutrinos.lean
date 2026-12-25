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
- `StandardModel.generationsWithRightHandedNeutrinos_succ_eq_directSum_one` : the fermions of
  `N + 1` generations are those of `N` generations followed by those of one generation.
- `StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_finProdFinEquiv` : a
  generator acts on each generation as on one generation, and does not mix the generations.
- `StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_one_eq_smul_diagonal` :
  with one generation, the hypercharge generator acts on each fermion by its hypercharge.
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

/-- With one generation, a generator acts on the first `15` fermions as in `oneGeneration`, and
  by zero on the right-handed neutrino, the last fermion. -/
lemma representationMatrix_generationsWithRightHandedNeutrinos_one (a : GaugeAlgebra) :
    (generationsWithRightHandedNeutrinos 1).representationMatrix a =
      (oneGeneration.directSum (trivial GaugeAlgebra 1)).representationMatrix a := by
  have h (i : Fin (15 + 1)) : Fin.natAdd 0 i = i := Fin.ext (Nat.zero_add _)
  refine Matrix.ext fun i j => ?_
  have hij := representationMatrix_directSum_natAdd_natAdd (trivial GaugeAlgebra 0)
    (oneGeneration.directSum (trivial GaugeAlgebra 1)) a i j
  rwa [h, h] at hij

/-- One generation with its right-handed neutrino is `oneGeneration` followed by one Standard
  Model singlet. -/
lemma generationsWithRightHandedNeutrinos_one :
    generationsWithRightHandedNeutrinos 1 = oneGeneration.directSum (trivial GaugeAlgebra 1) :=
  FermionRepresentation.ext representationMatrix_generationsWithRightHandedNeutrinos_one

/-- The fermions of `N + 1` generations are those of `N` generations followed by those of one
  generation, each generation with its right-handed neutrino. -/
lemma generationsWithRightHandedNeutrinos_succ_eq_directSum_one (N : ℕ) :
    generationsWithRightHandedNeutrinos (N + 1) = (generationsWithRightHandedNeutrinos N).directSum
      (generationsWithRightHandedNeutrinos 1) := by
  rw [generationsWithRightHandedNeutrinos_one, generationsWithRightHandedNeutrinos_succ]

/-- A Standard Model generator acts between two fermions of the same generation as between the
  same fermions of one generation with its right-handed neutrino. It does not take a fermion to
  one of another generation. Here `finProdFinEquiv (f, x)` is the fermion `x` of generation `f`. -/
lemma representationMatrix_generationsWithRightHandedNeutrinos_finProdFinEquiv (N : ℕ)
    (a : GaugeAlgebra) (f g : Fin N) (x y : Fin 16) :
    (generationsWithRightHandedNeutrinos N).representationMatrix a
        ((finProdFinEquiv (f, x)).cast (Nat.mul_comm N 16))
        ((finProdFinEquiv (g, y)).cast (Nat.mul_comm N 16)) =
      if f = g then (generationsWithRightHandedNeutrinos 1).representationMatrix a x y else 0 := by
  induction N with
  | zero => exact f.elim0
  | succ N ih =>
    have hcast (f : Fin N) (x : Fin 16) :
        (finProdFinEquiv (f.castSucc, x)).cast (Nat.mul_comm (N + 1) 16) =
          Fin.castAdd 16 ((finProdFinEquiv (f, x)).cast (Nat.mul_comm N 16)) := Fin.ext rfl
    have hlast (x : Fin 16) :
        (finProdFinEquiv (Fin.last N, x)).cast (Nat.mul_comm (N + 1) 16) =
          Fin.natAdd (16 * N) x := Fin.ext (Nat.add_comm _ _)
    rw [generationsWithRightHandedNeutrinos_succ_eq_directSum_one]
    refine Fin.lastCases ?_ (fun f => ?_) f <;> refine Fin.lastCases ?_ (fun g => ?_) g
    · rw [hlast, hlast, representationMatrix_directSum_natAdd_natAdd, ite_eq_left rfl]
    · rw [hlast, hcast, representationMatrix_directSum_natAdd_castAdd,
        ite_eq_right (Fin.castSucc_lt_last g).ne']
    · rw [hcast, hlast, representationMatrix_directSum_castAdd_natAdd,
        ite_eq_right (Fin.castSucc_lt_last f).ne]
    · rw [hcast, hcast, representationMatrix_directSum_castAdd_castAdd, ih]
      simp only [Fin.castSucc_inj]

/-- With one generation, the hypercharge generator acts on each fermion by its hypercharge, which
  is zero for the right-handed neutrino, the last fermion. -/
lemma representationMatrix_generationsWithRightHandedNeutrinos_one_eq_smul_diagonal
    (y : U1LieAlgebra) :
    (generationsWithRightHandedNeutrinos 1).representationMatrix (0, 0, y) =
      U1LieAlgebra.toReal y • Matrix.diagonal fun i =>
        ((Fin.append hypercharge (fun _ : Fin 1 => 0) i : ℝ) : ℂ) := by
  have hne (i : Fin 15) (j : Fin 1) : Fin.castAdd 1 i ≠ Fin.natAdd 15 j :=
    finSumFinEquiv.injective.ne Sum.inl_ne_inr
  rw [representationMatrix_generationsWithRightHandedNeutrinos_one]
  refine Matrix.ext fun i j => ?_
  refine Fin.addCases (m := 15) (n := 1) (fun i => ?_) (fun i => ?_) i <;>
  refine Fin.addCases (m := 15) (n := 1) (fun j => ?_) (fun j => ?_) j
  · simp only [representationMatrix_directSum_castAdd_castAdd,
      representationMatrix_oneGeneration_eq_smul_diagonal_hypercharge, Matrix.smul_apply,
      Matrix.diagonal_apply, Fin.castAdd_inj, Fin.append_left]
  · rw [representationMatrix_directSum_castAdd_natAdd, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ (hne i j), smul_zero]
  · rw [representationMatrix_directSum_natAdd_castAdd, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ (hne j i).symm, smul_zero]
  · simp only [representationMatrix_directSum_natAdd_natAdd, representationMatrix_trivial,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.diagonal_apply, Fin.append_right,
      Complex.ofReal_zero, ite_self, smul_zero]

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
