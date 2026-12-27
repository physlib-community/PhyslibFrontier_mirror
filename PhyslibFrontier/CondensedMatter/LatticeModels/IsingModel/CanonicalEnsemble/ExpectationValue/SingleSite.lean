/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.Trigonometry.Tanh
/-!

# The magnetisation of a single site in the Ising model

## i. Overview

Take the finite region made of a single site `x`, with every other spin held fixed by the boundary
condition. The spin at `x` then feels its neighbours only through the sum `h` of their values. Its
magnetisation is `tanh (β J h)`. Here `β` is the inverse temperature and `J` the coupling
constant.

In a ferromagnet, raising neighbouring spins raises this magnetisation by at most `tanh (β J)`
times the rise of `h`. This bounds the influence that each neighbour has on a spin.

## ii. Key results

- `IsingModel.expectationValue_singleton_toReal` : the magnetisation of a single site with fixed
  neighbours.
- `IsingModel.expectationValue_singleton_toReal_sub_le` : raising neighbouring spins raises the
  magnetisation of a single site by at most `tanh (β J)` times the rise of their sum.

## iii. Table of contents

- A. The magnetisation of a single site
- B. The influence of the neighbouring spins

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases, Section 4.3,
  proof of [Lemma 4.13](https://arxiv.org/html/math/9905031#S4.Thmthm13) (the probability that the
  spin at a site points up, given all other spins). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open CanonicalEnsemble IsingSpin

variable {V : Type} [DecidableEq V] (I : IsingModel V) (τ : V → IsingSpin)
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The magnetisation of a single site -/

/-- The magnetisation of a single site `x` whose neighbouring spins are fixed by the boundary
condition is `tanh (β J h)`. Here `β` is the inverse temperature, `J` the coupling constant and
`h` the sum of the values of the neighbouring spins. -/
lemma expectationValue_singleton_toReal (x : V) :
    I.expectationValue {x} τ kB T (fun σ => (σ x).toReal) =
      Real.tanh (T.β kB * I.coupling * ∑ y ∈ I.graph.neighborFinset x, (τ y).toReal) := by
  set h := ∑ y ∈ I.graph.neighborFinset x, (τ y).toReal with hh
  set e := (Equiv.funUnique ({x} : Finset V) IsingSpin).symm
  have hx (s : IsingSpin) : withBoundaryCondition (e s) τ x = s :=
    withBoundaryCondition_apply_of_mem _ _ (Finset.mem_singleton_self x)
  have hE (s : IsingSpin) :
      (I.canonicalEnsemble {x} τ).energy (e s) = -I.coupling * s.toReal * h := by
    rw [canonicalEnsemble_energy, energy_singleton, hx, hh]
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    rw [withBoundaryCondition_apply_of_notMem]
    exact Finset.notMem_singleton.2 ((I.graph.mem_neighborFinset x y).1 hy).ne'
  have hZ : (I.canonicalEnsemble {x} τ).mathematicalPartitionFunction kB T =
      Real.exp (T.β kB * I.coupling * h) + Real.exp (-(T.β kB * I.coupling * h)) := by
    rw [mathematicalPartitionFunction_of_fintype, ← e.sum_comp, sum_univ, hE, hE]
    simp [mul_assoc]
  rw [expectationValue_eq_sum, ← e.sum_comp, sum_univ, hx, hx]
  simp only [canonicalEnsemble_probability, ← canonicalEnsemble_energy, hE, hZ, toReal_up,
    toReal_down, Real.tanh_eq]
  ring_nf

/-! ## B. The influence of the neighbouring spins -/

variable {I τ} in
/-- In a ferromagnet, raising the boundary condition from `τ` to `τ'` raises the magnetisation of
a single site `x` by at most `tanh (β J)` times the rise of the sum of the values of the
neighbouring spins. Here `β` is the inverse temperature and `J` the coupling constant. -/
lemma expectationValue_singleton_toReal_sub_le (hJ : 0 ≤ I.coupling) {τ' : V → IsingSpin}
    (hτ : τ ≤ τ') (x : V) :
    I.expectationValue {x} τ' kB T (fun σ => (σ x).toReal) -
        I.expectationValue {x} τ kB T (fun σ => (σ x).toReal) ≤
      Real.tanh (T.β kB * I.coupling) *
        ∑ y ∈ I.graph.neighborFinset x, ((τ' y).toReal - (τ y).toReal) := by
  rw [expectationValue_singleton_toReal, expectationValue_singleton_toReal]
  set a := T.β kB * I.coupling
  have ha : 0 ≤ a := mul_nonneg (T.β kB).coe_nonneg hJ
  have key (S : Finset V) (h : ℝ) :
      Real.tanh (a * (h + ∑ y ∈ S, ((τ' y).toReal - (τ y).toReal))) - Real.tanh (a * h) ≤
        Real.tanh a * ∑ y ∈ S, ((τ' y).toReal - (τ y).toReal) := by
    induction S using Finset.induction_on generalizing h with
    | empty => simp
    | insert y S hy ih =>
      have hy₂ : Real.tanh (a * (h + ((τ' y).toReal - (τ y).toReal))) - Real.tanh (a * h) ≤
          Real.tanh a * ((τ' y).toReal - (τ y).toReal) := by
        rcases (hτ y).eq_or_lt with heq | hlt
        · simp [heq]
        · rw [toReal_sub_toReal_of_lt hlt, mul_comm (Real.tanh a),
            show a * (h + 2) = a * (h + 1) + a by ring, show a * h = a * (h + 1) - a by ring]
          exact Real.tanh_add_sub_tanh_sub_le ha _
      rw [Finset.sum_insert hy, ← add_assoc, mul_add (Real.tanh a)]
      linarith [ih (h + ((τ' y).toReal - (τ y).toReal))]
  simpa only [Finset.sum_sub_distrib, add_sub_cancel] using
    key (I.graph.neighborFinset x) (∑ y ∈ I.graph.neighborFinset x, (τ y).toReal)

end IsingModel

end Physlib.CondensedMatter
