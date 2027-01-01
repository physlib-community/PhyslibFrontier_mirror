/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.MomentumSector.SectorAction
public import Mathlib.LinearAlgebra.Trace
/-!

# Symmetries commuting with translations on pairs of sharp momentum states

## i. Overview

A symmetry `Q` commuting with the momentum operators acts on the sharp states of momentum `p`
through `sectorAction p Q` (Weinberg's `b(p)`). On two-particle states with sharp momenta `p`
and `k` it acts through `pairSectorAction p k Q = sectorAction p Q ⊗ 1 + 1 ⊗ sectorAction k Q`,
one particle at a time. This is how the total charge of `Q` acts on such pairs. A conserved
momentum component acts on these pairs as the same component of the total momentum `p + k`.
For sectors with finitely many states, the trace on the pairs is fixed by the traces and numbers
of states of the two sectors, and so is the trace of the product of the actions of two
symmetries.

## ii. Key results

- `PairChannel.pairSectorAction` : the action on pairs of sharp momentum states.
- `PairChannel.totalCharge_comp_map_subtype` : the total charge on pairs of sharp states.
- `PairChannel.pairSectorAction_momentum` : conserved momentum components act as the total
  momentum.
- `PairChannel.trace_pairSectorAction` : the trace of the action on pairs.
- `PairChannel.trace_pairSectorAction_mul` : the trace of the product of two actions on pairs.

## iii. Table of contents

- A. The action on pairs of sharp momentum states
- B. Numbers and momenta
- C. The trace on pairs

## iv. References

* J. Mandula, Coleman–Mandula theorem, Scholarpedia 10(2):7476 (2015),
  [sketch of the proof](https://www.scholarpedia.org/article/Coleman-Mandula_theorem),
  the generators commuting with the momentum [ref: mandula2015_scholarpedia].
* S. Weinberg, The Quantum Theory of Fields, Vol. III,
  [Chapter 24](https://doi.org/10.1017/CBO9781139644198.003), Appendix, the
  Coleman–Mandula theorem [ref: weinberg2000_qft3].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {d : ℕ} {S : Module.End ℂ (H ⊗[ℂ] H)} {P : Fin 1 ⊕ Fin d → Module.End ℂ H}

/-!

## A. The action on pairs of sharp momentum states

-/

/-- The operator by which a symmetry commuting with the momentum operators acts on
two-particle states with sharp momenta `p` and `k`, through its operator on each particle's
momentum sector. -/
def pairSectorAction (p k : Lorentz.Vector d) (Q : translationCentralizer S P) :
    Module.End ℂ (momentumSector P p ⊗[ℂ] momentumSector P k) :=
  TensorProduct.map (sectorAction p Q) LinearMap.id +
    TensorProduct.map LinearMap.id (sectorAction k Q)

variable {p k : Lorentz.Vector d} {Q : translationCentralizer S P}

lemma pairSectorAction_tmul (u : momentumSector P p) (v : momentumSector P k) :
    pairSectorAction p k Q (u ⊗ₜ[ℂ] v) = sectorAction p Q u ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] sectorAction k Q v := by
  simp [pairSectorAction]

/-- On two-particle states with sharp momenta `p` and `k`, a symmetry commuting with
translations acts on each particle through its operator on that particle's momentum sector. -/
lemma totalCharge_comp_map_subtype (Q : translationCentralizer S P) :
    totalCharge (Q : Module.End ℂ H) ∘ₗ
        TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype =
      TensorProduct.map (momentumSector P p).subtype (momentumSector P k).subtype ∘ₗ
        pairSectorAction p k Q := by
  apply TensorProduct.ext'
  intro u v
  simp [totalCharge_tmul, pairSectorAction_tmul]

/-!

## B. Numbers and momenta

-/

/-- A symmetry acting on each of two sharp momentum sectors as a number acts on the pairs with
these momenta as the sum of the two numbers. -/
lemma pairSectorAction_eq_smul_one {c c' : ℂ} (hp : sectorAction p Q = c • 1)
    (hk : sectorAction k Q = c' • 1) : pairSectorAction p k Q = (c + c') • 1 := by
  apply TensorProduct.ext'
  intro u v
  simp [pairSectorAction_tmul, hp, hk, add_smul, TensorProduct.smul_tmul']

/-- A conserved momentum component acts on two-particle states with sharp momenta as
multiplication by the same component of the total momentum. -/
lemma pairSectorAction_momentum {i : Fin 1 ⊕ Fin d} (hP : P i ∈ translationCentralizer S P) :
    pairSectorAction p k ⟨P i, hP⟩ = (((p + k) i : ℝ) : ℂ) • 1 := by
  rw [pairSectorAction_eq_smul_one (sectorAction_momentum hP) (sectorAction_momentum hP)]
  simp

/-!

## C. The trace on pairs

-/

/-- The trace of the action of a symmetry on the pairs of sharp momenta `p` and `k` is the sum,
over the two particles, of the trace on that particle's sector times the number of states of the
other particle. -/
lemma trace_pairSectorAction [Module.Finite ℂ (momentumSector P p)]
    [Module.Finite ℂ (momentumSector P k)] :
    LinearMap.trace ℂ _ (pairSectorAction p k Q) =
      LinearMap.trace ℂ _ (sectorAction p Q) * Module.finrank ℂ (momentumSector P k) +
        Module.finrank ℂ (momentumSector P p) * LinearMap.trace ℂ _ (sectorAction k Q) := by
  rw [pairSectorAction, map_add, LinearMap.trace_tensorProduct', LinearMap.trace_tensorProduct',
    LinearMap.trace_id, LinearMap.trace_id]

/-- The trace of the product of the actions of two symmetries on the pairs of sharp momenta `p`
and `k` is fixed by the traces of their actions and of the products of their actions on the two
sectors. -/
lemma trace_pairSectorAction_mul [Module.Finite ℂ (momentumSector P p)]
    [Module.Finite ℂ (momentumSector P k)] {R : translationCentralizer S P} :
    LinearMap.trace ℂ _ (pairSectorAction p k Q * pairSectorAction p k R) =
      LinearMap.trace ℂ _ (sectorAction p Q * sectorAction p R) *
          Module.finrank ℂ (momentumSector P k) +
        LinearMap.trace ℂ _ (sectorAction p Q) * LinearMap.trace ℂ _ (sectorAction k R) +
        LinearMap.trace ℂ _ (sectorAction p R) * LinearMap.trace ℂ _ (sectorAction k Q) +
        Module.finrank ℂ (momentumSector P p) *
          LinearMap.trace ℂ _ (sectorAction k Q * sectorAction k R) := by
  simp only [pairSectorAction, ← Module.End.one_eq_id, add_mul, mul_add,
    ← TensorProduct.map_mul, one_mul, mul_one, map_add, LinearMap.trace_tensorProduct',
    LinearMap.trace_one]
  ring

end PairChannel
